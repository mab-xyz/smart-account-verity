// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import "@openzeppelin/contracts/utils/cryptography/EIP712.sol";
import "@openzeppelin/contracts/utils/cryptography/signers/draft-ERC7739.sol";
import "@openzeppelin/contracts/interfaces/IERC1271.sol";
import "@openzeppelin/contracts/utils/StorageSlot.sol";
//import "hardhat/console.sol";

/**
 * @title ArbitraryExecutor
 *
 * One entry point, `doIt`, executes any call (target, ETH value, calldata) on behalf of this contract,
 * provided the call is authorized by an EIP-712 signature of the owner. Anyone may relay the signed
 * message; the relayer gains nothing beyond what the owner signed.
 *
 * ## Deployment history
 *
 * This source was modified in place on 2026-10-12, with explicit operator approval, instead of being
 * copied to a V2 file. The bytecode of the earlier version, kept at git commit 1589a6b, is
 * still live as the base of the AaveTrader v1/v2/v3 instances on Arbitrum (addresses in defi_driver.py).
 * Those instances keep the old behavior: immutable domain separator, EOA-only owner, and lossy revert
 * forwarding. Only contracts compiled from this source after that date get the behavior below.
 *
 * ## Authorization
 *
 * - The owner is the address in the ERC-1967 admin slot, set to the deployer in the constructor. There
 *   is no function to change it.
 * - The owner may be an EOA or a contract. An EOA, including an EIP-7702 delegated EOA, signs with its key
 *   (ECDSA). A contract, e.g. a Safe, authorizes through ERC-1271 `isValidSignature`.
 * - Each message carries the current nonce. The nonce increments on every successful execution, so a
 *   signature executes at most once per contract. A failed execution reverts the whole transaction,
 *   the nonce is not consumed and the same signature can be retried.
 * - Messages have no deadline. A signature stays valid until its nonce is used. To cancel a signed but
 *   unsubmitted message, the owner executes any other message with the same nonce.
 *
 * ## EIP-712 domain, and why it is computed per call
 *
 * The signed digest commits to a domain (name "ArbitraryExecutor", version "1", chainId,
 * verifyingContract = this contract). That binding is what stops a signature made for one executor
 * from being accepted by another.
 *
 * The earlier version computed the domain once in the constructor and stored it as an `immutable`.
 * Immutables live in the bytecode, so when the contract is used as a delegatecall implementation
 * behind a proxy or clone, every proxy runs the implementation's bytecode and checks signatures against
 * the implementation's address, not its own. All proxies of the same owner then shared one domain
 * while each had its own nonce. One signature executed on each of them, and on the implementation.
 *
 * This version inherits OpenZeppelin `EIP712`, which uses the cached domain only when `address(this)` and
 * `block.chainid` still equal their values at construction, and otherwise rebuilds it. A direct deployment
 * sees the same digest as before, so existing signing code is unchanged. A proxy gets a domain bound to the
 * proxy's own address. A chain fork gets a domain bound to the new chain id. Clients must therefore sign
 * with `verifyingContract` = the address they send `doIt` to.
 *
 * Storage note: `EIP712` declares two string storage slots, unused for names under 32 bytes. They
 * occupy slots 0 and 1, so `nonce` moved from slot 0 to slot 2. Never upgrade a proxy from the old
 * implementation to this one; deploy fresh.
 *
 * ## Failed calls
 *
 * If the target reverts, `doIt` reverts with the target's revert data unchanged: `Error(string)`,
 * `Panic(uint256)` and custom errors with any arguments reach the caller exactly as the target produced
 * them. A target that reverts without data yields `CallFailed(0)`, kept for compatibility with the
 * earlier version. A call that succeeds at the EVM level emits `ExecutionSuccess`, even if it returns
 * `false` (ERC-20 style).
 *
 * ## Signing as this contract: ERC-1271 `isValidSignature` (via ERC-7739)
 *
 * `doIt` covers everything this contract does *itself* with a transaction. Many protocols instead
 * authorize an account with an *off-chain signature*. A contract has no private key, so such protocols
 * ask the account through ERC-1271: they call `isValidSignature(hash, signature)` on it and accept
 * if it returns the magic value `0x1626ba7e`. Without this function, all of the following treat the
 * executor as unable to sign:
 *
 * - Permit2 signature-based approvals (SignatureTransfer `permitTransferFrom`, AllowanceTransfer `permit`).
 *   Permit2 checks `claimedSigner.code.length`. For an address with code it calls `isValidSignature` with
 *   Permit2's own EIP-712 digest instead of using ecrecover. Lets a spender pull tokens from the executor
 *   with a signed, deadline-bound permit instead of a standing on-chain allowance.
 * - CoW Swap orders. The order is posted with signing scheme `eip1271`, and both the CoW API and
 *   GPv2Settlement call `isValidSignature(orderDigest, signature)` on the executor at settlement.
 * - UniswapX orders. The swapper signs a Permit2 `permitWitnessTransferFrom` whose witness is the
 *   order, so it goes through the same Permit2 ERC-1271 path as above.
 * - OpenSea listings and offers (Seaport). When the offerer has code, Seaport calls
 *   `isValidSignature(orderDigest, signature)` on it, with the order's EIP-712 digest.
 * - Off-chain login, Sign-In with Ethereum (EIP-4361) and similar. For contract accounts the verifier
 *   (viem `verifyMessage`, the siwe library, a backend) calls `isValidSignature(hashMessage(text), signature)`.
 *
 * Each of these still needs the on-chain groundwork done through `doIt` first: an ERC-20 `approve` to
 * Permit2, to CoW's GPv2VaultRelayer or to Seaport's conduit, or `setApprovalForAll` for NFTs. That on-chain
 * approval is the master switch. A signature can never move more than what the executor has approved,
 * and revoking the approval through `doIt` kills every outstanding signature at once. Two of the
 * protocols also have a signature-free route through `doIt`: CoW `setPreSignature` and Seaport `validate`.
 *
 * ### Why not simply check the owner's signature on `hash`
 *
 * The same owner key controls several contracts built on this code: standalone executors and AaveTrader
 * instances. If `isValidSignature` accepted the owner's signature on the bare `hash`, one signed Permit2
 * permit would be valid for every one of them. A spender could then pull the same tokens from each
 * contract. That is the cross-instance replay of finding AE-01, applied to permits that move funds.
 *
 * ### How: ERC-7739 nested signatures (OpenZeppelin `ERC7739`)
 *
 * The owner does not sign the app's digest directly. It signs a wrapper that also names this executor:
 *
 * - Typed data, e.g. a Permit2 permit or a CoW order: the owner signs, under the app's EIP-712 domain,
 *   `TypedDataSign(<App struct> contents, string name, string version, uint256 chainId,
 *   address verifyingContract, bytes32 salt)`. The last five fields are this executor's domain:
 *   "ArbitraryExecutor", "1", the chain id, address(this) and 0. A hardware wallet displays it as ordinary
 *   EIP-712, so it shows the permit's token, amount, spender and deadline, plus which executor is signing.
 *   The signature passed to the app is
 *   `ownerSig ‖ appDomainSeparator ‖ contentsHash ‖ contentsDescr ‖ uint16(contentsDescr.length)`.
 *   The contract checks that `appDomainSeparator` and `contentsHash` really produce the `hash` it was asked
 *   about, rebuilds the wrapper with its own domain and verifies `ownerSig` on it.
 * - Plain messages, e.g. login: the owner signs `PersonalSign(bytes prefixed)` under this executor's own
 *   domain, where `prefixed` is the EIP-191 message.
 *
 * Because the wrapper contains address(this), a signature is valid for exactly one executor. A `doIt`
 * signature can never pass as an ERC-1271 signature, or the reverse, because the signed structs have
 * different type hashes. The owner is checked with the same rule as `doIt` (`_isValidOwnerSignature`):
 * an EOA key, or the owner contract's own ERC-1271.
 *
 * Detection: `isValidSignature(0x7739…7739, "")` returns `0x77390001`, the ERC-7739 support probe.
 *
 * ### Consequences to keep in mind
 *
 * - A signature made here is as powerful as a `doIt` signature, within the limits of the on-chain
 *   approvals. Read what you sign.
 * - Such signatures do not consume this contract's nonce. Their replay protection is the app's own
 *   nonce and deadline: Permit2 nonces, CoW order uid, Seaport counter. Cancel them through the app,
 *   e.g. Permit2 `invalidateUnorderedNonces`, CoW `invalidateOrder`, Seaport `incrementCounter`, all
 *   callable via `doIt`, or by revoking the on-chain approval.
 * - The client must build the ERC-7739 envelope; a wallet asked to sign the bare app message is not enough.
 *   viem has helpers (`viem/experimental/erc7739`). With a raw key, sign the `TypedDataSign` or
 *   `PersonalSign` typed data described above and append the envelope bytes.
 */
contract ArbitraryExecutor is ERC7739 {
    /**
     * @dev Storage slot with the admin of the contract.
     * This is the keccak-256 hash of "eip1967.proxy.admin" subtracted by 1.
     */
    // solhint-disable-next-line private-vars-leading-underscore
    bytes32 internal constant ADMIN_SLOT = 0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103;

    /**
     * @dev Returns the current admin.
     *
     * TIP: To get this value clients can read directly from the storage slot shown below (specified by ERC-1967) using
     * the https://eth.wiki/json-rpc/API#eth_getstorageat[`eth_getStorageAt`] RPC call.
     * `0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103`
     */
    function owner() public view returns (address) {
        return StorageSlot.getAddressSlot(ADMIN_SLOT).value;
    }

    /// @dev Raised when the target reverts without revert data. The code is always 0.
    error CallFailed(uint256 code);

    // Execute Message Type Hash
    bytes32 private constant EXECUTE_TYPEHASH =
        keccak256("Execute(address target,uint256 value,bytes data,uint256 nonce)");

    uint256 private nonce = 0;

    struct ExecuteMessage {
        address target;      // Contract address to call
        uint256 value;       // ETH value to send
        bytes data;          // Call data
        uint256 nonce;       // Must equal getNonce()
    }

    event ExecutionSuccess(address indexed target, uint256 value, bytes data, uint256 nonce);

    constructor() EIP712("ArbitraryExecutor", "1") {
        StorageSlot.getAddressSlot(ADMIN_SLOT).value = msg.sender;
    }

    /**
     * @dev Get the current nonce value
     */
    function getNonce() public view returns (uint256) {
        return nonce;
    }

    /**
     * @dev Execute an arbitrary contract call if the message is authorized by the owner.
     * @param message The execution message containing target, value, data, and nonce
     * @param signature The owner's EIP-712 signature (EOA), or the owner's ERC-1271 signature data (contract)
     */
    function doIt(ExecuteMessage calldata message, bytes calldata signature) external payable {
        // Check nonce hasn't been used
        require(message.nonce == nonce, "Bad Nonce");

        bytes32 structHash = keccak256(
            abi.encode(
                EXECUTE_TYPEHASH,
                message.target,
                message.value,
                keccak256(message.data),
                message.nonce
            )
        );
        // Domain is bound to address(this) at call time, see the contract documentation.
        bytes32 hash = _hashTypedDataV4(structHash);

        require(_isValidOwnerSignature(hash, signature), "Invalid signature");

        // Check contract has enough ETH if value > 0
        require(address(this).balance >= message.value, "Insufficient contract balance");

        // Mark nonce as used, before the external call (checks-effects-interactions)
        nonce += 1;

        // Execute the call. `call`, never `delegatecall`: the target cannot write this contract's storage.
        (bool success, bytes memory returnData) = message.target.call{value: message.value}(message.data);

        if (!success) {
            if (returnData.length == 0) {
                revert CallFailed(0);
            }
            // Bubble the target's revert data byte for byte.
            assembly {
                revert(add(returnData, 0x20), mload(returnData))
            }
        }
        emit ExecutionSuccess(message.target, message.value, message.data, message.nonce);
    }

    /**
     * @dev True if `signature` authorizes `hash` for the current owner.
     *
     * Same acceptance rule as OpenZeppelin `SignatureChecker.isValidSignatureNow(address,bytes32,bytes)`,
     * with one widening: an ECDSA signature by the owner's key is accepted even when the owner has code,
     * so an EIP-7702 delegated EOA can still sign with its key. OpenZeppelin's version would send such an
     * owner to ERC-1271 only.
     *
     * `SignatureChecker` itself is not imported: in OpenZeppelin 5.4 it depends on `Bytes`, which uses the
     * `mcopy` opcode and requires solc >= 0.8.24 with the Cancun EVM. This repo compiles with solc 0.8.20
     * for the Shanghai EVM (hardhat, forge and deployer.py), and AaveTrader inherits this contract.
     *
     * The ERC-1271 call is a `staticcall`, so the owner contract cannot re-enter or change state.
     * A malformed or high-s ECDSA signature yields false here, reported as "Invalid signature".
     */
    function _isValidOwnerSignature(bytes32 hash, bytes calldata signature) internal view returns (bool) {
        address signer = owner();
        (address recovered, ECDSA.RecoverError err, ) = ECDSA.tryRecover(hash, signature);
        if (err == ECDSA.RecoverError.NoError && recovered == signer) {
            return true;
        }
        if (signer.code.length == 0) {
            return false;
        }
        (bool success, bytes memory result) = signer.staticcall(
            abi.encodeCall(IERC1271.isValidSignature, (hash, signature))
        );
        return (success &&
            result.length >= 32 &&
            abi.decode(result, (bytes32)) == bytes32(IERC1271.isValidSignature.selector));
    }

    /**
     * @dev ERC-7739 hook: OpenZeppelin `ERC7739.isValidSignature` unwraps the nested signature, rebuilds the
     * digest bound to this executor, and asks this function whether the owner signed it. Same rule as `doIt`.
     */
    function _rawSignatureValidation(bytes32 hash, bytes calldata signature) internal view override returns (bool) {
        return _isValidOwnerSignature(hash, signature);
    }

    /**
     * @dev Get the EIP-712 domain separator for this contract at its current address and chain.
     */
    function getDomainSeparator() external view returns (bytes32) {
        return _domainSeparatorV4();
    }

    /**
     * @dev Get the execute message type hash
     */
    function getExecuteTypeHash() external pure returns (bytes32) {
        return EXECUTE_TYPEHASH;
    }

    /**
     * @dev Allow contract to receive ETH
     */
    receive() external payable {}

    /**
     * @dev Emergency withdrawal function for owner.
     * Pays with `transfer` (2300 gas stipend): an owner contract whose receive/fallback needs more gas,
     * e.g. one that writes storage, cannot use this. Such an owner withdraws through `doIt` instead,
     * with a signed message (target = owner, value = balance, data = empty).
     */
    function emergencyWithdraw() public {
        require(msg.sender == owner(), "Not authorized");
        payable(owner()).transfer(address(this).balance);
    }
}
