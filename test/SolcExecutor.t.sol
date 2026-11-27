// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {ArbitraryExecutor} from "../ArbitraryExecutor.sol";
import {ExecutorSuite} from "./ExecutorSuite.sol";
import {IExecutor} from "./IExecutor.sol";

/// The Solidity reference, compiled by solc from `ArbitraryExecutor.sol`.
contract SolcExecutorTest is ExecutorSuite {
    function deployExecutor(address deployer) internal override returns (IExecutor e) {
        vm.prank(deployer);
        e = IExecutor(address(new ArbitraryExecutor()));
    }
}
