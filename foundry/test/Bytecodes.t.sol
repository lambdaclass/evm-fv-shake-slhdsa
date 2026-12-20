// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function split(string calldata input, string calldata delimiter) external pure returns (string[] memory);
    function parseBytes(string calldata hexString) external pure returns (bytes memory);
}

/// Checks each runtime of `bytecodes.txt` against the size and the Keccak-256 digest that
/// `EvmShakeSlhDsa/Checks/Bytecode.lean` proves for the Lean code of the same line.
contract BytecodesTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256('hevm cheat code')))));

    /// The index, size and Keccak-256 digest of the runtime on line `name`.
    function expected(string memory name) internal pure returns (uint256 index, uint256 size, bytes32 digest) {
        bytes32 n = keccak256(bytes(name));
        if (n == keccak256("XOF")) return (0, 4562, 0x0052dd7ff6344f30f1e92a8922aad5789b927e9f8a68a4f9b5519b205a59a2be); // xofBytecode
        if (n == keccak256("LEAN160")) return (1, 1509, 0x7cc2d448b4ea929b795b22b5f4e6027b18cc2fd044a58808472215fb4630d8b1); // leanSphincsCode
        if (n == keccak256("SLH128S")) return (2, 5804, 0xc70a924381e884a25e78497f133df17fd6f06f58a62501e6651b5781585c6fec); // fips128sCode
        if (n == keccak256("SLH128F")) return (3, 5805, 0xa154d8d4453c5b06fd07a4481c39dd130ec19cbb48bf34da676878c9df02bb72); // fips128fCode
        if (n == keccak256("SLH192S")) return (4, 5806, 0x2353070d2039772588851457bd2259909bf346b7d451689890c85f75fa8ff8f9); // fips192sCode
        if (n == keccak256("SLH192F")) return (5, 5805, 0xfb9966723b133aeb3d1bd37cc61c2fbd24913aa78f508994b94d3113cef8a952); // fips192fCode
        if (n == keccak256("SLH256S")) return (6, 5803, 0x53002f2290701ea4882d0212e889078de1536f408d10ec3701757e6098490a7c); // fips256sCode
        if (n == keccak256("SLH256F")) return (7, 5804, 0x264e2fc96257fa48dfbb83ea04453ae283f159c65cf64035fe772203f150d70a); // fips256fCode
        revert(string.concat("unknown line in bytecodes.txt: ", name));
    }

    function test_bytecodes_txt_matches_lean() public view {
        string[] memory lines = vm.split(vm.readFile("bytecodes.txt"), "\n");
        uint256 seen;
        for (uint256 i = 0; i < lines.length; i++) {
            if (bytes(lines[i]).length == 0) continue;
            string[] memory entry = vm.split(lines[i], "=");
            require(entry.length == 2, "a line of bytecodes.txt is not NAME=HEX");
            // PERM is the permutation subroutine alone, not one of the eight runtimes.
            if (keccak256(bytes(entry[0])) == keccak256("PERM")) continue;
            (uint256 index, uint256 size, bytes32 digest) = expected(entry[0]);
            require(seen & (1 << index) == 0, string.concat("line repeated in bytecodes.txt: ", entry[0]));
            seen |= 1 << index;
            bytes memory code = vm.parseBytes(string.concat("0x", entry[1]));
            require(code.length == size, string.concat(entry[0], ": size differs from Checks/Bytecode.lean"));
            require(keccak256(code) == digest, string.concat(entry[0], ": keccak256 differs from Checks/Bytecode.lean"));
        }
        require(seen == (1 << 8) - 1, "bytecodes.txt lacks one of the eight runtimes");
    }
}
