// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";
import {IExecutor} from "./IExecutor.sol";
import {Target} from "./Target.sol";

/// The same suite against every build of the executor: `deployExecutor` is the only difference.
abstract contract ExecutorSuite is Test {
    bytes32 constant EXECUTE_TYPEHASH = keccak256("Execute(address target,uint256 value,bytes data,uint256 nonce)");
    bytes32 constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    uint256 constant N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;
    /// The executor's balance at the start of every test.
    uint256 constant FUNDS = 10 ether;
    /// The value most tests send or forward.
    uint256 constant AMOUNT = 1 ether;
    /// The value sent to an EOA.
    uint256 constant EOA_AMOUNT = 3 ether;
    /// The two ECDSA recovery ids.
    uint8 constant V_LOW = 27;
    uint8 constant V_HIGH = 28;

    uint256 ownerKey = 0xA11CE;
    address ownerAddr;
    uint256 otherKey = 0xB0B;
    IExecutor ex;
    Target target;

    /// Deploys a fresh executor whose deployer (owner) is `deployer`.
    function deployExecutor(address deployer) internal virtual returns (IExecutor);

    function setUp() public {
        ownerAddr = vm.addr(ownerKey);
        ex = deployExecutor(ownerAddr);
        target = new Target();
        vm.deal(address(ex), FUNDS);
    }

    // ---- signing helpers ----

    function digestFor(address executor, IExecutor.ExecuteMessage memory m) internal view returns (bytes32) {
        bytes32 domainSeparator = keccak256(
            abi.encode(DOMAIN_TYPEHASH, keccak256("ArbitraryExecutor"), keccak256("1"), block.chainid, executor)
        );
        bytes32 structHash = keccak256(abi.encode(EXECUTE_TYPEHASH, m.target, m.value, keccak256(m.data), m.nonce));
        return keccak256(abi.encodePacked("\x19\x01", domainSeparator, structHash));
    }

    function sign(uint256 key, address executor, IExecutor.ExecuteMessage memory m)
        internal
        view
        returns (bytes memory)
    {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digestFor(executor, m));
        return abi.encodePacked(r, s, v);
    }

    function msgFor(address to, uint256 value, bytes memory data) internal view returns (IExecutor.ExecuteMessage memory) {
        return IExecutor.ExecuteMessage(to, value, data, ex.getNonce());
    }

    function hitMsg(uint256 x, uint256 value) internal view returns (IExecutor.ExecuteMessage memory) {
        return msgFor(address(target), value, abi.encodeCall(Target.hit, (x)));
    }

    // ---- views ----

    function test_ownerIsDeployer() public view {
        assertEq(ex.owner(), ownerAddr);
        assertEq(ex.getNonce(), 0);
    }

    function test_eip712Domain() public view {
        (bytes1 f, string memory name, string memory version, uint256 cid, address vc, bytes32 salt, uint256[] memory ext) =
            ex.eip712Domain();
        assertEq(f, bytes1(0x0f));
        assertEq(name, "ArbitraryExecutor");
        assertEq(version, "1");
        assertEq(cid, block.chainid);
        assertEq(vc, address(ex));
        assertEq(salt, bytes32(0));
        assertEq(ext.length, 0);
    }

    // ---- execution ----

    function test_executes_and_increments_nonce() public {
        IExecutor.ExecuteMessage memory m = hitMsg(7, AMOUNT);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.prank(address(0xDEAD)); // anyone may relay
        ex.doIt(m, sig);
        assertEq(ex.getNonce(), 1);
        assertEq(target.lastSender(), address(ex));
        assertEq(target.lastValue(), AMOUNT);
        assertEq(target.lastData(), m.data);
        assertEq(address(target).balance, AMOUNT);
        assertEq(address(ex).balance, FUNDS - AMOUNT);
    }

    function test_plain_eth_transfer_to_eoa() public {
        address payable to = payable(address(0xBEEF));
        IExecutor.ExecuteMessage memory m = msgFor(to, EOA_AMOUNT, "");
        ex.doIt(m, sign(ownerKey, address(ex), m));
        assertEq(to.balance, EOA_AMOUNT);
    }

    function test_relayer_value_is_forwarded() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, AMOUNT / 2);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.deal(address(this), AMOUNT);
        // forge-lint: disable-next-line(arbitrary-send-eth) -- the test pays the executor on purpose
        ex.doIt{value: AMOUNT}(m, sig);
        assertEq(address(ex).balance, FUNDS + AMOUNT - AMOUNT / 2);
    }

    function test_success_returning_false_is_success() public {
        IExecutor.ExecuteMessage memory m = msgFor(address(target), 0, abi.encodeCall(Target.returnFalse, ()));
        ex.doIt(m, sign(ownerKey, address(ex), m));
        assertEq(ex.getNonce(), 1);
    }

    function test_receive_accepts_eth() public {
        vm.deal(address(this), AMOUNT);
        // forge-lint: disable-next-line(arbitrary-send-eth,low-level-calls) -- sends plain ETH to test `receive`
        (bool ok,) = address(ex).call{value: AMOUNT}("");
        assertTrue(ok);
        assertEq(address(ex).balance, FUNDS + AMOUNT);
    }

    function test_call_to_eoa_and_empty_code_target() public {
        IExecutor.ExecuteMessage memory m = msgFor(address(0x1234), 0, hex"deadbeef");
        ex.doIt(m, sign(ownerKey, address(ex), m));
        assertEq(ex.getNonce(), 1);
    }

    // ---- authorization ----

    function test_replay_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        bytes memory sig = sign(ownerKey, address(ex), m);
        ex.doIt(m, sig);
        vm.expectRevert(bytes("Bad Nonce"));
        ex.doIt(m, sig);
    }

    function test_future_nonce_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        m.nonce = 1;
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.expectRevert(bytes("Bad Nonce"));
        ex.doIt(m, sig);
    }

    function test_wrong_signer_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        bytes memory sig = sign(otherKey, address(ex), m);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, sig);
        assertEq(ex.getNonce(), 0);
    }

    function test_tampered_fields_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        bytes memory sig = sign(ownerKey, address(ex), m);
        IExecutor.ExecuteMessage memory t = hitMsg(1, 0);
        t.target = address(0xBAD);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(t, sig);
        t = hitMsg(1, 1);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(t, sig);
        t = hitMsg(2, 0);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(t, sig);
    }

    function test_cross_instance_replay_rejected() public {
        IExecutor other = deployExecutor(ownerAddr);
        vm.deal(address(other), FUNDS);
        IExecutor.ExecuteMessage memory m = hitMsg(1, AMOUNT);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.expectRevert(bytes("Invalid signature"));
        other.doIt(m, sig);
        ex.doIt(m, sig);
        assertEq(address(other).balance, FUNDS);
    }

    function test_cross_chain_replay_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.chainId(block.chainid + 1);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, sig);
    }

    function test_high_s_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(ownerKey, digestFor(address(ex), m));
        bytes memory flipped = abi.encodePacked(r, bytes32(N - uint256(s)), v == V_LOW ? V_HIGH : V_LOW);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, flipped);
        ex.doIt(m, abi.encodePacked(r, s, v));
    }

    function test_bad_length_and_v_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(ownerKey, digestFor(address(ex), m));
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, abi.encodePacked(r, s)); // 64 bytes (EIP-2098 not accepted)
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, abi.encodePacked(r, s, v, uint8(0))); // 66 bytes
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, abi.encodePacked(r, s, uint8(v + 2)));
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, "");
    }

    function test_zero_signature_rejected() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, new bytes(65));
    }

    // ---- failed calls: revert data byte for byte, nonce not consumed ----

    function expectBubble(bytes memory data, bytes memory expected) internal {
        IExecutor.ExecuteMessage memory m = msgFor(address(target), 0, data);
        bytes memory sig = sign(ownerKey, address(ex), m);
        // forge-lint: disable-next-line(low-level-calls) -- reads the raw revert bytes
        (bool ok, bytes memory ret) = address(ex).call(abi.encodeCall(IExecutor.doIt, (m, sig)));
        assertFalse(ok);
        assertEq(ret, expected);
        assertEq(ex.getNonce(), 0);
    }

    function test_bubbles_error_string() public {
        expectBubble(abi.encodeCall(Target.revertString, ()), abi.encodeWithSignature("Error(string)", "target says no"));
    }

    function test_bubbles_custom_error() public {
        expectBubble(
            abi.encodeCall(Target.revertCustom, ()),
            abi.encodeWithSelector(Target.Custom.selector, 42, address(target), "custom")
        );
    }

    function test_bubbles_panic() public {
        expectBubble(abi.encodeCall(Target.revertPanic, ()), abi.encodeWithSignature("Panic(uint256)", 0x32));
    }

    function test_bubbles_empty_revert() public {
        expectBubble(abi.encodeCall(Target.revertEmpty, ()), "");
    }

    function test_insufficient_balance_reverts_empty_and_keeps_nonce() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, FUNDS + AMOUNT);
        bytes memory sig = sign(ownerKey, address(ex), m);
        // forge-lint: disable-next-line(low-level-calls) -- reads the raw revert bytes
        (bool ok, bytes memory ret) = address(ex).call(abi.encodeCall(IExecutor.doIt, (m, sig)));
        assertFalse(ok);
        assertEq(ret, "");
        assertEq(ex.getNonce(), 0);
        ex.doIt(hitMsg(1, AMOUNT), sign(ownerKey, address(ex), hitMsg(1, AMOUNT)));
        assertEq(ex.getNonce(), 1);
    }

    function test_failed_signature_can_be_retried() public {
        IExecutor.ExecuteMessage memory m = msgFor(address(target), 0, abi.encodeCall(Target.revertString, ()));
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.expectRevert(abi.encodeWithSignature("Error(string)", "target says no"));
        ex.doIt(m, sig);
        // same nonce still open: the owner cancels by executing another message with it
        IExecutor.ExecuteMessage memory c = hitMsg(0, 0);
        ex.doIt(c, sign(ownerKey, address(ex), c));
        vm.expectRevert(bytes("Bad Nonce"));
        ex.doIt(m, sig);
    }

    // ---- fuzz ----

    function testFuzz_executes_any_call(bytes calldata data, uint256 value, uint256 x) public {
        value = bound(value, 0, FUNDS);
        IExecutor.ExecuteMessage memory m = msgFor(address(target), value, abi.encodePacked(Target.hit.selector, x, data));
        ex.doIt(m, sign(ownerKey, address(ex), m));
        assertEq(target.lastData(), m.data);
        assertEq(target.lastValue(), value);
        assertEq(ex.getNonce(), 1);
    }

    function testFuzz_only_owner_signature(uint256 key, bytes calldata data) public {
        key = bound(key, 1, N - 1);
        vm.assume(key != ownerKey);
        IExecutor.ExecuteMessage memory m = msgFor(address(target), 0, data);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, sign(key, address(ex), m));
    }

    function testFuzz_random_signature_bytes_rejected(bytes calldata sig) public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0);
        vm.expectRevert(bytes("Invalid signature"));
        ex.doIt(m, sig);
    }
}
