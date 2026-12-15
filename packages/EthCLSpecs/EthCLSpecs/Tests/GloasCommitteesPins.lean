import EthCLSpecs.Gloas.EpochProcessing

/-!
# `EthCLSpecs.Tests.GloasCommitteesPins`: the empty-selection pins

The pins for `compute_balance_weighted_selection`'s `assert total > 0`
(`gloas/beacon-chain.md:1213`) and its `uint64` loop counter, which no conformance vector
reaches. The pins hash through the FFI `Sha256` (`fastHasherTag`), so `native_decide`. The
counter pin builds no `State`, so it runs as a `#guard`.

Fires on `lake build EthCLSpecsTests` (`just ethcl-test`).
-/

set_option autoImplicit false

open EthCLLib.Spec
open EthCLLib.PySpecTests
open SizzLean
open SizzLean.Cache
open SizzLean.Hasher

namespace EthCLSpecs.Tests.GloasCommitteesPins

open EthCLSpecs.Gloas

/-- The pins' state-machine monad over the minimal preset. -/
private abbrev PinM := EStateM StateTransitionError (@State minimal)

/-- A minimal Gloas state with one active 32 ETH validator, slashed or not. -/
private def oneValidatorState (slashed : Bool) : @State minimal :=
  letI : Preset := minimal
  let v : Validator :=
    { (default : Validator) with
      effectiveBalance := 32000000000, slashed,
      exitEpoch := Const.farFutureEpoch, withdrawableEpoch := Const.farFutureEpoch }
  { (default : @EthCLSpecs.Gloas.BeaconState minimal) with
    validators := ⟨#[v]⟩, balances := ⟨#[32000000000]⟩ }

/-- An empty `indices` rejects with `.assert`. -/
private def pinSelectionEmptyRejects : Bool :=
  letI : Preset := minimal
  letI : HasherTag := fastHasherTag
  match computeBalanceWeightedSelection (oneValidatorState false) #[] ByteArray.empty 1 true with
  | .error (.assert _) => true
  | _ => false
example : pinSelectionEmptyRejects = true := by native_decide

/-- `process_proposer_lookahead` rejects with `.assert` when the only validator is slashed,
and passes when it is not. -/
private def pinProposerLookaheadAllSlashedRejects : Bool :=
  letI : Preset := minimal
  letI : Config := minimalConfig
  letI : HasherTag := fastHasherTag
  let run (slashed : Bool) := (processProposerLookahead : PinM Unit).run (oneValidatorState slashed)
  (match run true with | .error (.assert _) _ => true | _ => false) &&
  (match run false with | .ok _ _ => true | _ => false)
example : pinProposerLookaheadAllSlashedRejects = true := by native_decide

/-- `process_ptc_window` rejects with `.assert` when a slot has no committee member. One
validator leaves all but one slot empty. -/
private def pinPtcWindowFewActiveRejects : Bool :=
  letI : Preset := minimal
  letI : Config := minimalConfig
  letI : HasherTag := fastHasherTag
  match (processPtcWindow : PinM Unit).run (oneValidatorState false) with
  | .error (.assert _) _ => true
  | _ => false
example : pinPtcWindowFewActiveRejects = true := by native_decide

/-- `cbwsAux` mirrors the spec's loop order: the size check exits first, so a full selection
returns at any `i`, even the unreachable `i = 2**64`, which no driver-driven run reaches. The
tail increment is the spec's `i += 1`, so the last pass at `i = 2**64 - 1` throws on the
increment, whether or not it filled the selection. -/
private def pinSamplerCounterOverflow : Bool :=
  letI : Preset := minimal
  letI : HasherTag := fastHasherTag
  -- One candidate (`total = 1`): validator `3` with a 32 ETH effective balance, and no
  -- shuffle, so `perm` is empty. The binders are the caller's facts: `total > 0`, the
  -- shuffle facts (vacuous with `shuffle = false`), `len(selected) ≤ size`, and the digest
  -- invariant (a pass at `i % 16 ≠ 0` reads 32 bytes).
  let run (i : Nat) (randomBytes : ByteArray) (selected : Array ValidatorIndex)
      (hSelected : selected.size ≤ 1) (hBytes : i % 16 ≠ 0 → randomBytes.size = 32) :=
    cbwsAux #v[(3 : ValidatorIndex)] #[] #v[(32000000000 : Gwei)] ByteArray.empty 1 false i
      randomBytes selected (by decide) (fun h => nomatch h) hSelected hBytes
  let zeros : ByteArray := ByteArray.mk (Array.replicate 32 0)
  -- A full selection returns even at `i = 2**64`: the size check precedes the increment,
  -- the spec's `while` order. No pass runs, so no hash is drawn.
  (match run UInt64.size ByteArray.empty #[7] (by decide) (by decide) with
    | .ok sel => sel.toArray == #[7] | _ => false) &&
  -- A full selection returns at the last counter value. The pass would not draw a fresh
  -- hash there, so the digest invariant asks for a 32-byte buffer.
  (match run (UInt64.size - 1) zeros #[7] (by decide) (fun _ => by decide) with
    | .ok sel => sel.toArray == #[7] | _ => false) &&
  -- All-zero random bytes, so the last pass fills the selection and the increment throws
  -- the `.arithmetic` fault of `checkedSucc`.
  (match run (UInt64.size - 1) zeros #[] (by decide) (fun _ => by decide) with
    | .error (.arithmetic _) => true | _ => false)
#guard pinSamplerCounterOverflow

end EthCLSpecs.Tests.GloasCommitteesPins
