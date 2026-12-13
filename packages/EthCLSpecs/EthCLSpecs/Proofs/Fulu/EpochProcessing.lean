import EthCLSpecs.Fulu.EpochProcessing

/-!
# `EthCLSpecs.Proofs.Fulu.EpochProcessing`: the fresh proposers' length

`processProposerLookahead` refills the tail of the proposer lookahead with
`getBeaconProposerIndices`' array, keyed by the fill offset `shiftWindow` hands it. The
read is proof-carrying through a guard: the fill's positions run below the fresh window's
length, one epoch of proposers, so the guard holds at every reachable position, and past
it the arm returns the same `Inhabited` default the total read returned. That argument
rests on the producer's length: `getBeaconProposerIndices_size` states that the array
holds exactly one proposer per slot, `SLOTS_PER_EPOCH` entries, whatever the state. The
body cannot cite this module (it would close the import cycle), so the theorem is the
recorded justification of the read's bound, and the smoke gate is the behavioral check.

`computeProposerIndices` builds the array in two `mapM` passes over `Array.range
SLOTS_PER_EPOCH`, and a successful `mapM` preserves its input's length, so the theorem is
the length part of the two passes composed. Gloas and Heze inherit
`processProposerLookahead`, whose `getBeaconProposerIndices` call late-binds to their own
copies; this theorem is about the Fulu constant.
-/

set_option autoImplicit false

namespace EthCLSpecs.Proofs.Fulu

open EthCLLib.Spec (HasherTag liftErr)
open EthCLSpecs.Fulu (Preset BeaconState Epoch ValidatorIndex Bytes32 getBeaconProposerIndices
  computeProposerIndices computeStartSlotAtEpoch getActiveValidatorIndices getSeed)
open EthCLSpecs.Fulu.Const (slotsPerEpoch domainBeaconProposer)

/-- A bind whose result succeeds: the left action succeeded with some `a`, and `k a`
produced the result. -/
private theorem exceptBind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {b : β}
    (h : (Bind.bind x k) = Except.ok b) : ∃ a, x = Except.ok a ∧ k a = Except.ok b := by
  cases x with
  | error e => exact absurd h (by simp [Bind.bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

/-- A successful `List.mapM` returns one element per input position, so the output list is
as long as the input. -/
private theorem listMapM_ok_length {α β : Type} {e : Type}
    (f : α → Except e β) :
    ∀ (l : List α) (out : List β), l.mapM f = Except.ok out → out.length = l.length := by
  intro l
  induction l with
  | nil =>
    intro out h
    simp [List.mapM_nil, Pure.pure, Except.pure] at h
    simp [h]
  | cons a l ih =>
    intro out h
    rw [List.mapM_cons] at h
    simp only [Bind.bind, Except.bind, Except.pure, Pure.pure] at h
    split at h
    · simp at h
    · next _ b hml =>
      split at h
      · simp at h
      · next _ v bs =>
        have hlen := ih v bs
        simp only [Except.ok.injEq] at h
        rw [← h]
        simp [hlen]

/-- A successful `Array.mapM` returns one element per input position, so the output array
is as long as the input. -/
private theorem arrayMapM_ok_size {α β : Type} {e : Type}
    (f : α → Except e β) (xs : Array α) (arr : Array β)
    (h : xs.mapM f = Except.ok arr) : arr.size = xs.size := by
  rw [Array.mapM_eq_mapM_toList] at h
  obtain ⟨out, hl, hres⟩ := exceptBind_ok h
  simp only [Except.ok.injEq] at hres
  subst hres
  have hlen := listMapM_ok_length f xs.toList out hl
  simp [hlen, Array.length_toList]

/-- `compute_proposer_indices` returns one proposer per slot: a successful run holds
exactly `SLOTS_PER_EPOCH` entries, whatever the state. Both phases are `mapM` passes over
the slot positions, so the length is the input's. -/
theorem computeProposerIndices_size [Preset] [HasherTag] :
    ∀ (state : BeaconState) (epoch : Epoch) (seed : Bytes32) (indices : Array ValidatorIndex)
        (arr : Array ValidatorIndex),
      computeProposerIndices state epoch seed indices = Except.ok arr →
        arr.size = slotsPerEpoch := by
  intro state epoch seed indices arr h
  unfold computeProposerIndices at h
  obtain ⟨startSlot, -, h⟩ := exceptBind_ok h
  obtain ⟨seeds, hseeds, h⟩ := exceptBind_ok h
  have h1 := arrayMapM_ok_size _ _ _ hseeds
  have h2 := arrayMapM_ok_size _ _ _ h
  rw [h2, h1, Array.size_range]

/-- `get_beacon_proposer_indices` returns one proposer per slot: a successful run holds
exactly `SLOTS_PER_EPOCH` entries, whatever the state. This is the bound the
proposer-lookahead refill leans on: the fill's positions run below one epoch's worth of
fresh proposers, so the guarded read holds at every reachable position. -/
theorem getBeaconProposerIndices_size [Preset] [HasherTag] :
    ∀ (state : BeaconState) (epoch : Epoch) (arr : Array ValidatorIndex),
      getBeaconProposerIndices state epoch = Except.ok arr →
        arr.size = slotsPerEpoch := by
  intro state epoch arr h
  unfold getBeaconProposerIndices at h
  obtain ⟨indices, -, h⟩ := exceptBind_ok h
  obtain ⟨seed, -, h⟩ := exceptBind_ok h
  exact computeProposerIndices_size state epoch seed indices arr h

end EthCLSpecs.Proofs.Fulu
