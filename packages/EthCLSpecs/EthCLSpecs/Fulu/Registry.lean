import EthCLSpecs.Fulu.Balances

/-!
# `EthCLSpecs.Fulu.Registry`: the registry read accessors (load order row 24)

`get_active_validator_indices` and `get_eligible_validator_indices`, the read-only
walks over the validator registry (`SPECS_ARCHITECTURE.md` §3.1 row 24). These sit
**below** `Committees` (which needs the active set) and below the registry
*mutators* (`initiateValidatorExit`, `slashValidator`), which need
`getBeaconProposerIndex` and so float above `Committees` into `RegistryUpdates`,
the read/write seam of §3.3. Splitting the registry concern this way, reads low /
writes high, is what the seam forces; it is not a by-kind split for its own sake.
-/

set_option autoImplicit false

open EthCLLib.Spec

namespace EthCLSpecs.Fulu

state_section

/-- `get_active_validator_indices` (`fulu/minimal.py:1454-1462`). The comprehension casts
each active registry position with `ValidatorIndex(index)`, a checked `Uint64` cast, so the
body casts through `CLUint64.ofNat?` at the same point (`SPEC_ARITHMETIC.md` §4.5): only
for an active validator, in registry order. The cast raises only for a position at or past
`2^64`, which no real registry reaches; the result type still carries it. -/
forkdef getActiveValidatorIndices (state : State) (epoch : Epoch) :
    Checked (Array ValidatorIndex) := do
  let validators := state.validators.toArray
  let mut active : Array ValidatorIndex := #[]
  for h : i in [0 : validators.size] do
    if isActiveValidator validators[i] epoch then
      active := active.push (← CLUint64.ofNat? i)
  return active

/-- `get_eligible_validator_indices` (for rewards / inactivity,
`fulu/mainnet.py:1805-1812`). The comprehension's `previous_epoch + 1` is the pyspec's
checked `Epoch` add, and Python's `or` / `and` short-circuit, so the sum forms only for a
slashed validator the previous epoch left inactive; the fold binds it inside that branch
(`SPEC_ARITHMETIC.md` §4.3) and the result carries the fault. Each kept position is cast
with the checked `ValidatorIndex(index)` after its predicate, as in the comprehension. The fold
runs over `List.finRange`, the positions `range(len(state.validators))` in order, so each
position is a `Fin validators.size` and the registry read carries its bound. -/
forkdef getEligibleValidatorIndices (state : State) : Checked (Array ValidatorIndex) := do
  let prevEpoch := previousEpochOf state
  let validators := state.validators.toArray
  (List.finRange validators.size).foldlM (init := #[]) fun out i => do
    let validator := validators[i]
    if isActiveValidator validator prevEpoch then
      pure (out.push (← CLUint64.ofNat? i.val))
    else if validator.slashed then
      let nextEpoch ← prevEpoch + 1
      if nextEpoch < validator.withdrawableEpoch then pure (out.push (← CLUint64.ofNat? i.val))
      else pure out
    else pure out

/-- The registry index of the first validator whose `pubkey` equals `pk`, or `none` when no
validator carries that pubkey. The single home for the `validator_pubkeys.index(pubkey)` scan
of the pending-deposit, withdrawal-request, consolidation-request, and sync-aggregate paths.

The position comes back as a `Fin state.validators.size`, so it carries its registry bound
(Approach B of `FUTURE_WORK.md`). Lean core's `Array.findFinIdx?` proves the bound once, at the
scan. A caller reads `state.validators[vi]` with no further proof, and a caller that needs the
plain `Nat` takes `vi.val`. `Proofs/Fulu/Registry.lean` states that `vi.val` is the position
`findIdx?` returns. A call site that needs a `ValidatorIndex` forms the pyspec's checked
`ValidatorIndex(...)` cast itself (`CLUint64.ofNat?`), so only the scan and the pubkey key
live here.

`state.validators.size` and `state.validators.toArray.size` are the same term after the
`abbrev`s unfold (`SSZList` in Fulu, `ProgressiveList` in Gloas and Heze), so the scan's
`Fin` has the declared type in every fork that inherits this body. -/
forkdef validatorIndexByPubkey? (state : State) (pk : BLSPubkey) :
    Option (Fin state.validators.size) :=
  state.validators.toArray.findFinIdx? (·.pubkey == pk)

end

end EthCLSpecs.Fulu
