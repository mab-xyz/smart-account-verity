// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Records every call it receives; reverts in the shape selected by the first calldata byte.
// forge-lint: disable-next-line(locked-ether) -- a sink: tests read the ETH it received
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
