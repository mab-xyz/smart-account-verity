import ArbitraryExecutor

/-!
Axiom check, run by `scripts/gates.sh` as `lake env lean scripts/Axioms.lean`.

Every theorem declared in an `ArbitraryExecutor` module may use only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); `sorryAx` and `Lean.ofReduceBool`
(`native_decide`) fail the check. Every theorem in `required` (the README's theorem tables)
must exist, so renaming or deleting one fails too. Silent on success.
-/

open Lean Elab Command

/-- The theorems the README states. -/
def required : List Name := [
  -- ArbitraryExecutor/Proofs.lean
  `ArbitraryExecutor.Proofs.constructor_sets_owner,
  `ArbitraryExecutor.Proofs.views_keep_state,
  `ArbitraryExecutor.Proofs.receive_keeps_state,
  `ArbitraryExecutor.Proofs.eip712Domain_value,
  `ArbitraryExecutor.Proofs.doIt_requires_owner_signature,
  `ArbitraryExecutor.Proofs.doIt_increments_nonce_before_call,
  `ArbitraryExecutor.Proofs.doIt_increments_nonce,
  `ArbitraryExecutor.Proofs.doIt_keeps_owner,
  `ArbitraryExecutor.Proofs.doIt_consumes_nonce,
  `ArbitraryExecutor.Proofs.doIt_no_replay,
  -- ArbitraryExecutor/Liveness.lean
  `ArbitraryExecutor.Proofs.doIt_revert_cases,
  `ArbitraryExecutor.Proofs.doIt_bad_nonce,
  `ArbitraryExecutor.Proofs.doIt_succeeds,
  `ArbitraryExecutor.Proofs.doIt_rejects_signature,
  `ArbitraryExecutor.Proofs.doIt_fails_if_target_fails,
  `ArbitraryExecutor.Proofs.doIt_can_succeed,
  `ArbitraryExecutor.Proofs.doIt_bubbles_target_revert,
  `ArbitraryExecutor.Proofs.doIt_can_bubble,
  -- ArbitraryExecutor/Standard.lean
  `ArbitraryExecutor.Spec.digest_eq_eip712,
  `ArbitraryExecutor.Spec.digest_inj
]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]
  for n in required do
    unless env.contains n do
      problems := problems.push s!"missing theorem {n}"
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`ArbitraryExecutor).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.filter (fun a => !standardAxioms.contains a)
    unless extra.isEmpty do
      problems := problems.push s!"{n} uses {extra.toList}"
  unless problems.isEmpty do
    throwError (String.intercalate "\n" problems.toList)
