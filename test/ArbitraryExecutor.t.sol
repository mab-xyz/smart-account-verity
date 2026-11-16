// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import "forge-std/Test.sol";
import "../ArbitraryExecutor.sol";

interface IExecutor {
    struct ExecuteMessage {
        address target;
        uint256 value;
        bytes data;
        uint256 nonce;
    }

    function owner() external view returns (address);
    function getNonce() external view returns (uint256);
    function doIt(ExecuteMessage calldata message, bytes calldata signature) external payable;
    function eip712Domain()
        external
        view
        returns (bytes1, string memory, string memory, uint256, address, bytes32, uint256[] memory);
}

/// Records every call it receives; reverts in the shape selected by the first calldata byte.
contract Target {
    error Custom(uint256 a, address b, string c);

    address public lastSender;
    uint256 public lastValue;
    bytes public lastData;
    uint256 public calls;

    function hit(uint256 x) external payable returns (uint256) {
        lastSender = msg.sender;
        lastValue = msg.value;
        lastData = msg.data;
        calls += 1;
        return x;
    }

    function revertString() external pure {
        revert("target says no");
    }

    function revertCustom() external view {
        revert Custom(42, address(this), "custom");
    }

    function revertPanic() external pure returns (uint256) {
        uint256[] memory a = new uint256[](1);
        return a[2];
    }

    function revertEmpty() external pure {
        revert();
    }

    function returnFalse() external pure returns (bool) {
        return false;
    }

    receive() external payable {
        calls += 1;
        lastValue = msg.value;
        lastData = "";
        lastSender = msg.sender;
    }
}

/// The same suite against every build of the executor: `deployExecutor` is the only difference.
abstract contract ExecutorSuite is Test {
    bytes32 constant EXECUTE_TYPEHASH = keccak256("Execute(address target,uint256 value,bytes data,uint256 nonce)");
    bytes32 constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    uint256 constant N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;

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
        vm.deal(address(ex), 10 ether);
    }

    // ---- signing helpers ----

    function domainSeparator(address executor) internal view returns (bytes32) {
        return keccak256(
            abi.encode(DOMAIN_TYPEHASH, keccak256("ArbitraryExecutor"), keccak256("1"), block.chainid, executor)
        );
    }

    function digestFor(address executor, IExecutor.ExecuteMessage memory m) internal view returns (bytes32) {
        bytes32 structHash = keccak256(abi.encode(EXECUTE_TYPEHASH, m.target, m.value, keccak256(m.data), m.nonce));
        return keccak256(abi.encodePacked("\x19\x01", domainSeparator(executor), structHash));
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
        IExecutor.ExecuteMessage memory m = hitMsg(7, 1 ether);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.prank(address(0xDEAD)); // anyone may relay
        ex.doIt(m, sig);
        assertEq(ex.getNonce(), 1);
        assertEq(target.lastSender(), address(ex));
        assertEq(target.lastValue(), 1 ether);
        assertEq(target.lastData(), m.data);
        assertEq(address(target).balance, 1 ether);
        assertEq(address(ex).balance, 9 ether);
    }

    function test_plain_eth_transfer_to_eoa() public {
        address payable to = payable(address(0xBEEF));
        IExecutor.ExecuteMessage memory m = msgFor(to, 3 ether, "");
        ex.doIt(m, sign(ownerKey, address(ex), m));
        assertEq(to.balance, 3 ether);
    }

    function test_relayer_value_is_forwarded() public {
        IExecutor.ExecuteMessage memory m = hitMsg(1, 0.5 ether);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.deal(address(this), 1 ether);
        ex.doIt{value: 1 ether}(m, sig);
        assertEq(address(ex).balance, 10.5 ether);
    }

    function test_success_returning_false_is_success() public {
        IExecutor.ExecuteMessage memory m = msgFor(address(target), 0, abi.encodeCall(Target.returnFalse, ()));
        ex.doIt(m, sign(ownerKey, address(ex), m));
        assertEq(ex.getNonce(), 1);
    }

    function test_receive_accepts_eth() public {
        vm.deal(address(this), 1 ether);
        (bool ok,) = address(ex).call{value: 1 ether}("");
        assertTrue(ok);
        assertEq(address(ex).balance, 11 ether);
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
        vm.deal(address(other), 10 ether);
        IExecutor.ExecuteMessage memory m = hitMsg(1, 1 ether);
        bytes memory sig = sign(ownerKey, address(ex), m);
        vm.expectRevert(bytes("Invalid signature"));
        other.doIt(m, sig);
        ex.doIt(m, sig);
        assertEq(address(other).balance, 10 ether);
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
        bytes memory flipped = abi.encodePacked(r, bytes32(N - uint256(s)), v == 27 ? uint8(28) : uint8(27));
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
        IExecutor.ExecuteMessage memory m = hitMsg(1, 11 ether);
        bytes memory sig = sign(ownerKey, address(ex), m);
        (bool ok, bytes memory ret) = address(ex).call(abi.encodeCall(IExecutor.doIt, (m, sig)));
        assertFalse(ok);
        assertEq(ret, "");
        assertEq(ex.getNonce(), 0);
        ex.doIt(hitMsg(1, 1 ether), sign(ownerKey, address(ex), hitMsg(1, 1 ether)));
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
        value = bound(value, 0, 10 ether);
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

/// The Solidity reference, compiled by solc from `ArbitraryExecutor.sol`.
contract SolcExecutorTest is ExecutorSuite {
    function deployExecutor(address deployer) internal override returns (IExecutor e) {
        vm.prank(deployer);
        e = IExecutor(address(new ArbitraryExecutor()));
    }
}

/// The Verity build: `out/ArbitraryExecutor.bin` from `scripts/build-evm.sh`.
contract VerityExecutorTest is ExecutorSuite {
    function deployExecutor(address deployer) internal override returns (IExecutor e) {
        bytes memory code = vm.parseBytes(string.concat("0x", vm.readFile("out/ArbitraryExecutor.bin")));
        address addr;
        vm.prank(deployer);
        assembly {
            addr := create(0, add(code, 32), mload(code))
        }
        require(addr != address(0), "deploy failed");
        e = IExecutor(addr);
    }
}
