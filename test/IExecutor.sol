// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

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
