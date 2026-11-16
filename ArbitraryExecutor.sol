// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import "@openzeppelin/contracts/utils/cryptography/EIP712.sol";

/**
 * @title ArbitraryExecutor
 *
 * `doIt` executes any call (target, ETH value, calldata) from this contract, provided the owner signed it
 * as EIP-712 typed data. Anyone may relay the signed message.
 *
 * - The owner is the deployer, an EOA, fixed forever.
 * - Each message carries the current nonce, which increments on every successful execution: a signature
 *   executes at most once. A failed execution reverts entirely, so the nonce is not consumed.
 * - The domain (name "ArbitraryExecutor", version "1", chainId, verifyingContract = address(this)) binds a
 *   signature to one executor on one chain. OpenZeppelin `EIP712` rebuilds it when `address(this)` or
 *   `block.chainid` differ from construction (proxy, fork).
 * - If the target reverts, `doIt` reverts with the target's revert data unchanged.
 */
contract ArbitraryExecutor is EIP712 {
    bytes32 private constant EXECUTE_TYPEHASH =
        keccak256("Execute(address target,uint256 value,bytes data,uint256 nonce)");

    address public owner;
    uint256 private nonce;

    struct ExecuteMessage {
        address target;
        uint256 value;
        bytes data;
        uint256 nonce; // must equal getNonce()
    }

    constructor() EIP712("ArbitraryExecutor", "1") {
        owner = msg.sender;
    }

    function getNonce() public view returns (uint256) {
        return nonce;
    }

    function doIt(ExecuteMessage calldata message, bytes calldata signature) external payable {
        require(message.nonce == nonce, "Bad Nonce");

        bytes32 hash = _hashTypedDataV4(
            keccak256(
                abi.encode(EXECUTE_TYPEHASH, message.target, message.value, keccak256(message.data), message.nonce)
            )
        );
        (address recovered, ECDSA.RecoverError err, ) = ECDSA.tryRecover(hash, signature);
        require(err == ECDSA.RecoverError.NoError && recovered == owner, "Invalid signature");

        nonce += 1; // before the external call (checks-effects-interactions)

        (bool success, bytes memory returnData) = message.target.call{value: message.value}(message.data);
        if (!success) {
            assembly {
                revert(add(returnData, 0x20), mload(returnData))
            }
        }
    }

    receive() external payable {}
}
