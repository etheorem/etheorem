import EthCLSpecs.Gloas.Operations
import SizzLean.Proofs.ProgressiveListMap

/-!
# `EthCLSpecs.Proofs.Gloas.IsValidIndexedPayloadAttestation`: a two-layer characterization

An exact backend-generic characterization of
`EthCLSpecs.Gloas.isValidIndexedPayloadAttestation` (`Gloas/Operations.lean:676-706`).

**Layer 1** (`isValidIndexedPayloadAttestation_eq_true_iff_checks`) restates the
function's `if` / `||` / `!` control flow as a plain conjunction, one conjunct per
gate, with the two `Array.all`-based gates (adjacent nondecreasing check, in-range)
left exactly as the implementation's own literal booleans.

**Layer 2** (`isValidIndexedPayloadAttestation_eq_true_iff`) bridges those literal
gates into named propositions: non-empty, adjacent nondecreasing, every index in
range, and the configured `[CryptoBackend]` returning `true` on the exact pubkey
array, signing root, domain, and epoch the implementation computes.

**Why Layer 2's in-range gate binds a proof.** The implementation reads each pubkey
with `validators[i.toPlainNat]!`, which silently yields `default` past the end of the
registry. Layer 2 states the in-range gate as `∃ hRange : ∀ i ∈ idx, …`, so the
bound is in scope for the signature conjunct, whose pubkey array is then built by
`Array.attach` with genuine in-bounds proofs. No `!` survives into the semantic
statement, and the reading is unconditional. The `∃` is invisible in use: callers
still build the whole right-hand side with `⟨h1, h2, h3, h4⟩` and still project the
bound out with `.2.2.1`, since a `Prop`-valued binder is proof-irrelevant.

Layer 1 keeps `validators[i.toPlainNat]!` on purpose. Mirroring the implementation's
literal gates is that layer's entire job, and the implementation panics-by-default
there.

Statements bind plain `BeaconState` values. The Gloas `State` is that type, so the
state readers and the spec functions take `state` itself, and the reads spell
`state.validators`.

**Shared scope.** Sortedness is deliberately adjacent and non-strict (the PTC can
repeat a validator). This module does not assert uniqueness, full `List.Pairwise`
sortedness, or `Array.qsort` correctness. The signature conjunct names a backend
call returning `true`, not a cryptographic soundness claim. No mathlib.
-/

set_option autoImplicit false

namespace EthCLSpecs.Proofs.Gloas

open EthCLLib.Spec (CryptoBackend HasherTag blsFastAggregateVerify computeSigningRoot)
open scoped EthCLLib.Spec
open EthCLSpecs.Gloas (Preset ValidatorIndex BeaconState)
open EthCLSpecs.Gloas.Const (domainPtcAttester)
open EthCLSpecs.Gloas
  (IndexedPayloadAttestation isValidIndexedPayloadAttestation getDomain computeEpochAtSlot)
open SizzLean.Proofs (progressiveListMap_getElem!_eq_attachMap)

/-! ## Layer 1: the literal characterization -/

/-- Exact backend-generic characterization using the function's literal
`Array.all` validation gates. The body's reads are proof-carrying now: the adjacent
nondecreasing gate walks the attached range, and the pubkey array reads the registry
through the range fact the named range test binds (a proof-irrelevant `∃`, invisible in
use). -/
theorem isValidIndexedPayloadAttestation_eq_true_iff_checks [Preset] [HasherTag] [CryptoBackend]
    (state : BeaconState) (a : IndexedPayloadAttestation) :
    isValidIndexedPayloadAttestation state a = true ↔
      a.attestingIndices.toArray.size ≠ 0 ∧
      (Array.range (a.attestingIndices.toArray.size - 1)).attach.all
          (fun i => a.attestingIndices.toArray[i.1]'(by
            have h := Array.mem_range.mp i.2
            omega) ≤ a.attestingIndices.toArray[i.1 + 1]'(by
            have h := Array.mem_range.mp i.2
            omega)) = true ∧
      a.attestingIndices.toArray.all (fun i => i.toPlainNat < state.validators.size) = true ∧
      ∃ hRange : ∀ i ∈ a.attestingIndices.toArray, i.toPlainNat < state.validators.size,
        blsFastAggregateVerify
          (a.attestingIndices.toArray.attach.map
            (fun i => (state.validators[i.1.toPlainNat]'(hRange i.1 i.2)).pubkey))
          (computeSigningRoot a.data
            (getDomain state domainPtcAttester (computeEpochAtSlot a.data.slot)))
          a.signature = true := by
  unfold isValidIndexedPayloadAttestation
  -- `simp only` zeta-reduces the body's `let`s so the two gates are splittable.
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  split
  · -- The outer gate failed: `false`, so the right side cannot hold.
    rename_i hGate
    exact ⟨fun h => absurd h (by simp), fun h => by
      rcases hGate with hZero | hPairF
      · exact absurd (decide_eq_true_eq.mp hZero) h.1
      · exact absurd h.2.1 (by simpa using hPairF)⟩
  · -- The outer gate passed: the named range test binds the bound the reads use.
    rename_i hGate
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · split at h
      · -- The named range test passed: its proof and the body's own bind are in context,
        -- so `assumption` finds both without naming the split's hypotheses.
        have hAll :
            a.attestingIndices.toArray.all
              (fun i => i.toPlainNat < state.validators.size) = true := by assumption
        have hBodyEq :
            (blsFastAggregateVerify
              (a.attestingIndices.toArray.attach.map
                (fun i =>
                  (state.validators[i.1.toPlainNat]'(by
                    have h := Array.all_eq_true'.mp hAll i i.property
                    simpa using h)).pubkey))
              (computeSigningRoot a.data
                (getDomain state domainPtcAttester (computeEpochAtSlot a.data.slot)))
              a.signature) = true := by
          assumption
        have hSize : a.attestingIndices.toArray.size ≠ 0 := fun hz =>
          hGate (Or.inl (by simpa using hz))
        have hPair : (Array.range (a.attestingIndices.toArray.size - 1)).attach.all
            (fun i => a.attestingIndices.toArray[i.1]'(by
              have h := Array.mem_range.mp i.2
              omega) ≤ a.attestingIndices.toArray[i.1 + 1]'(by
              have h := Array.mem_range.mp i.2
              omega)) = true := by
          by_cases hp : (Array.range (a.attestingIndices.toArray.size - 1)).attach.all
              (fun i => a.attestingIndices.toArray[i.1]'(by
                have h := Array.mem_range.mp i.2
                omega) ≤ a.attestingIndices.toArray[i.1 + 1]'(by
                have h := Array.mem_range.mp i.2
                omega)) = true
          · exact hp
          · exact absurd hGate (fun hneg => hneg (Or.inr (by simpa using hp)))
        exact ⟨hSize, hPair, hAll,
          ⟨fun i hi => by simpa using Array.all_eq_true'.mp hAll i hi, hBodyEq⟩⟩
      · exact absurd h (by simp)
    · -- The gates compose: the reads agree with `hVerify` up to proof irrelevance.
      obtain ⟨hSizeNe, hPairT, hAll0, hRange, hVerify⟩ := h
      rw [dite_eq_left hAll0]
      exact hVerify

/-! ## Layer 2: private core-only bridge lemmas, then the public semantic theorem -/

/-- Bridges the adjacent nondecreasing check
`isValidIndexedPayloadAttestation` performs (the attached range walk) into an indexed
inequality between consecutive elements. -/
private theorem indexedPayloadAttestation_adjacentNondecreasing_iff (idx : Array ValidatorIndex) :
    ((Array.range (idx.size - 1)).attach.all
        (fun i => idx[i.1]'(by
          have h := Array.mem_range.mp i.2
          omega) ≤ idx[i.1 + 1]'(by
          have h := Array.mem_range.mp i.2
          omega)) = true ↔
      ∀ i (h : i + 1 < idx.size), idx[i]'(by omega) ≤ idx[i + 1]'h) := by
  have hSize : (Array.range (idx.size - 1)).attach.size = idx.size - 1 := by
    rw [Array.size_attach, Array.size_range]
  constructor
  · intro h i hi
    have hs : i < (Array.range (idx.size - 1)).attach.size := by rw [hSize]; omega
    have hget := Array.getElem_attach (xs := (Array.range (idx.size - 1))) hs
    simpa [hget, decide_eq_true_eq] using
      (Array.all_eq_true (p := fun i => decide (idx[i.1]'(by
          have h := Array.mem_range.mp i.2
          omega) ≤ idx[i.1 + 1]'(by
          have h := Array.mem_range.mp i.2
          omega))).mp h i hs)
  · intro h
    apply Array.all_eq_true.mpr
    intro j hj
    have hj' : j < idx.size - 1 := by rw [hSize] at hj; omega
    have hget := Array.getElem_attach (xs := (Array.range (idx.size - 1)))
      (by rw [hSize]; omega)
    have hgr := Array.getElem_range (n := idx.size - 1) (i := j)
      (by rw [Array.size_range]; omega)
    simp only [hget, hgr, decide_eq_true_eq]
    exact h j (by omega)

/-- Bridges the in-range check `isValidIndexedPayloadAttestation` performs
(`Array.all` over the elements) into a membership-indexed bound. The bound is an
arbitrary `n`, the validator-registry size the caller instantiates it at plays no
part in the argument. Membership rather than position, because the bound's consumer
is the pubkey map below, which reads `validators` at an element of `idx`. -/
private theorem indexedPayloadAttestation_indicesInRange_iff
    (n : Nat) (idx : Array ValidatorIndex) :
    idx.all (fun i => i.toPlainNat < n) = true ↔ ∀ i ∈ idx, i.toPlainNat < n := by
  simp only [Array.all_eq_true', decide_eq_true_eq]

/-- Public semantic characterization: non-empty, adjacent-nondecreasing, in-range
indices, and the configured `[CryptoBackend]` returning `true` on the
implementation's exact aggregate-verification call. The in-range conjunct binds its
proof so the pubkey array can be read in bounds; see the module docstring. -/
@[characterizes EthCLSpecs.Gloas.isValidIndexedPayloadAttestation]
theorem isValidIndexedPayloadAttestation_eq_true_iff [Preset] [HasherTag] [CryptoBackend]
    (state : BeaconState) (a : IndexedPayloadAttestation) :
    isValidIndexedPayloadAttestation state a = true ↔
      let idx := a.attestingIndices.toArray
      let validators := state.validators
      idx.size ≠ 0 ∧
      (∀ i (h : i + 1 < idx.size), idx[i]'(by omega) ≤ idx[i + 1]'h) ∧
      ∃ hRange : ∀ i ∈ idx, i.toPlainNat < validators.size,
        blsFastAggregateVerify
          (idx.attach.map (fun i => (validators[i.1.toPlainNat]'(hRange i.1 i.2)).pubkey))
          (computeSigningRoot a.data
            (getDomain state domainPtcAttester (computeEpochAtSlot a.data.slot)))
          a.signature = true := by
  rw [isValidIndexedPayloadAttestation_eq_true_iff_checks]
  simp only [indexedPayloadAttestation_adjacentNondecreasing_iff,
    indexedPayloadAttestation_indicesInRange_iff]
  -- The pair and range gates change shape; the trailing `∃` passes through, and the
  -- range gate is exactly the `∃`'s bound, so the two statements fold together.
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · rintro ⟨_, hRange, hVerify⟩
    exact ⟨hRange, hVerify⟩
  · rintro ⟨hRange, hVerify⟩
    exact ⟨hRange, hRange, hVerify⟩

end EthCLSpecs.Proofs.Gloas
