import Contracts.Common

namespace ArbitraryExecutor

open Contracts
open Verity hiding pure bind chainid contractAddress
open Verity.EVM.Uint256

/-!
# ArbitraryExecutor

`doIt` executes any call (target, ETH value, calldata) from this contract, provided the
owner signed it as EIP-712 typed data `Execute(target, value, data, nonce)` under the domain
(name "ArbitraryExecutor", version "1", chainId, verifyingContract = this). Anyone may relay.

Storage mirrors the Solidity layout: OpenZeppelin `EIP712` keeps slots 0 and 1 (unused for
short names), the owner (`ownerAddr`) is slot 2, `nonce` slot 3.

Memory: every hash input is written at the free-memory pointer (`mload 64`) without
advancing it; each value is consumed before the next write.
-/
verity_contract ArbitraryExecutor where
  storage
    ownerAddr : Address := slot 2
    nonce : Uint256 := slot 3

  struct ExecuteMessage where
    target : Address,
    value : Uint256,
    data : Bytes,
    nonce : Uint256

  constants
    -- keccak256("Execute(address target,uint256 value,bytes data,uint256 nonce)")
    executeTypeHash : Uint256 := keccakString "Execute(address target,uint256 value,bytes data,uint256 nonce)"
    -- keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)")
    domainTypeHash : Uint256 :=
      keccakString "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"
    nameHash : Uint256 := keccakString "ArbitraryExecutor"
    versionHash : Uint256 := keccakString "1"
    -- secp256k1 n / 2: OpenZeppelin `ECDSA.tryRecover` rejects a larger `s` (malleability)
    halfOrder : Uint256 := 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0

  constructor () := do
    let sender ← msgSender
    setStorageAddr ownerAddr sender

  receive := do
    pure ()

  function owner () : Address := do
    let o ← getStorageAddr ownerAddr
    return o

  function getNonce () : Uint256 := do
    let n ← getStorage nonce
    return n

  -- allow_post_interaction_writes: the only call before the nonce write is the ecrecover
  -- precompile, a staticcall (no reentry, no state change); the target call comes last.
  function payable allow_post_interaction_writes reentrancy_trusted doIt (message : ExecuteMessage, signature : Bytes)
    local_obligations [free_memory_scratch := assumed "Hash inputs and the signature are written at the free-memory pointer without advancing it; each value is read back before the next write, and the proofs reason on the written words."]
    : Unit := do
    let n ← getStorage nonce
    require (message.nonce == n) "Bad Nonce"
    let base := mload 64
    -- keccak256(message.data)
    unsafe "copy message.data to free memory to hash it" do
      copyBytes message.data base
    let dataHash := keccak256 base (bytesLength message.data)
    -- structHash = keccak256(abi.encode(EXECUTE_TYPEHASH, target, value, dataHash, nonce))
    unsafe "abi.encode of the Execute struct at free memory" do
      mstore base executeTypeHash
      mstore (add base 32) (addressToWord message.target)
      mstore (add base 64) message.value
      mstore (add base 96) dataHash
      mstore (add base 128) message.nonce
    let structHash := keccak256 base 160
    -- domainSeparator, bound to this contract and chain at call time
    let cid ← chainid
    let self ← contractAddress
    unsafe "abi.encode of the EIP712Domain struct at free memory" do
      mstore base domainTypeHash
      mstore (add base 32) nameHash
      mstore (add base 64) versionHash
      mstore (add base 96) cid
      mstore (add base 128) (addressToWord self)
    let domainSeparator := keccak256 base 160
    -- digest = keccak256("\x19\x01" ‖ domainSeparator ‖ structHash), 66 bytes as 3 aligned words
    unsafe "the 66-byte EIP-712 preimage, packed into aligned words" do
      mstore base (bitOr (shl 240 0x1901) (shr 16 domainSeparator))
      mstore (add base 32) (bitOr (shl 240 domainSeparator) (shr 16 structHash))
      mstore (add base 64) (shl 240 structHash)
    let digest := keccak256 base 66
    -- ECDSA.tryRecover(digest, signature): 65 bytes r ‖ s ‖ v, low s, non-zero signer
    require (bytesLength signature == 65) "Invalid signature"
    unsafe "copy the 65-byte signature to free memory" do
      copyBytes signature base
    let r := mload base
    let s := mload (add base 32)
    let vWord := mload (add base 64)
    require (s <= halfOrder) "Invalid signature"
    -- The ecrecover precompile through its ECM, not the EDSL `ecrecover`: same Yul, but in
    -- the executable semantics the answer comes from the call context's adversary (an
    -- oracle the theorems quantify over), whereas `ecrecover` is a fixed placeholder.
    let signer ← ecmCall Compiler.Modules.Precompiles.ecrecoverModule [digest, shr 248 vWord, r, s]
    let o ← getStorageAddr ownerAddr
    require (signer != 0) "Invalid signature"
    require (signer == addressToWord o) "Invalid signature"
    -- effects before the interaction
    setStorage nonce (add n 1)
    -- message.target.call{value: message.value}(message.data), bubbling revert data
    unsafe "copy message.data to free memory as calldata" do
      copyBytes message.data base
    ecmDo Compiler.Modules.Calls.callWithValueModule
      [addressToWord message.target, message.value, base, bytesLength message.data]

  -- ERC-5267, as inherited from OpenZeppelin `EIP712`: fields 0x0f, name, version,
  -- chainId, verifyingContract, salt 0, no extensions. ABI-encoded by hand as 12 words (the
  -- ABI JSON lists 12 uint256 outputs; the returned bytes are the ERC-5267 encoding).
  function eip712Domain () : Tuple [Uint256, Uint256, Uint256, Uint256, Uint256, Uint256, Uint256, Uint256, Uint256, Uint256, Uint256, Uint256] := do
    let cid ← chainid
    let self ← contractAddress
    return (shl 248 0x0f, 224, 288, cid, addressToWord self, 0, 352,
      17, 0x4172626974726172794578656375746f72000000000000000000000000000000,
      1, 0x3100000000000000000000000000000000000000000000000000000000000000,
      0)


end ArbitraryExecutor
