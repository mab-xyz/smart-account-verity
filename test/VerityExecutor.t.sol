// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {ExecutorSuite} from "./ExecutorSuite.sol";
import {IExecutor} from "./IExecutor.sol";

/// The Verity build: `out/ArbitraryExecutor.bin` from `scripts/build-evm.sh`.
contract VerityExecutorTest is ExecutorSuite {
    function deployExecutor(address deployer) internal override returns (IExecutor e) {
        // forge-lint: disable-next-line(unsafe-cheatcode) -- reads the bytecode build-evm.sh wrote
        bytes memory code = vm.parseBytes(string.concat("0x", vm.readFile("out/ArbitraryExecutor.bin")));
        address addr;
        vm.prank(deployer);
        // forge-lint: disable-next-line(inline-assembly) -- deploys raw creation bytecode
        assembly {
            addr := create(0, add(code, 32), mload(code))
        }
        require(addr != address(0), "deploy failed");
        e = IExecutor(addr);
    }
}
