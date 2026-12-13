import EthCLSpecs.Fulu.Committees

/-!
# `EthCLSpecs.Proofs.Fulu.Committees`: the shuffle's length and range

`compute_shuffled_permutation` (`fulu/minimal.py:1252-1275`) returns one position for each of
the `index_count` indices, and every position lies in `[0, index_count)`. `computeCommittee`
reads `perm[position]` and then `indices[perm[position]]`, and these two facts are the bounds
of those reads. `computeShuffledPermutation` (`Fulu/Committees.lean:52-89`) runs each round
over a `Vector (Fin indexCount) indexCount`, so both facts follow from the types once the
body unfolds: the vector's length is `indexCount`, and every `Fin indexCount` entry is below
`indexCount`. The empty registry takes the `#[]` branch, which states both facts trivially.

These two lemmas are the length and range parts of the shuffle's bijection claim. They carry
no `@[characterizes]` tag: the main contract is that the positions are a permutation of
`[0, index_count)`, and that also needs injectivity, which stays open.

`computeCommittee` (`Fulu/Committees.lean:144-184`) and `computeBalanceWeightedSelection`
(`Fulu/Committees.lean:296-329`) cannot cite these lemmas. This module imports the fork body,
and each child fork re-elaborates the body against its own shuffle. So each body proves the
same two facts inline, through tactics that unfold the shuffle by its unqualified name.
Gloas and Heze inherit `computeShuffledPermutation` as separate constants, and these
theorems say nothing about those.
-/

set_option autoImplicit false

namespace EthCLSpecs.Proofs.Fulu

open EthCLLib.Spec (HasherTag)
open EthCLSpecs.Fulu (Preset computeShuffledPermutation)

/-- The shuffle returns exactly one position per index: `len(compute_shuffled_permutation(n,
seed)) = n`. -/
theorem computeShuffledPermutation_size [Preset] [HasherTag] :
    ∀ (indexCount : Nat) (seed : ByteArray),
      (computeShuffledPermutation indexCount seed).size = indexCount := by
  intro indexCount seed
  unfold computeShuffledPermutation
  split <;> simp_all

/-- Every position the shuffle returns is below `indexCount`, so it indexes an array of
`indexCount` entries. -/
theorem computeShuffledPermutation_lt [Preset] [HasherTag] :
    ∀ (indexCount : Nat) (seed : ByteArray) (k : Nat)
      (hk : k < (computeShuffledPermutation indexCount seed).size),
      (computeShuffledPermutation indexCount seed)[k] < indexCount := by
  intro indexCount seed k hk
  -- Membership hides the dependent bound `hk` from `unfold`, so the case split on the
  -- empty branch can rewrite the shuffle freely.
  have hMem : ∀ p ∈ computeShuffledPermutation indexCount seed, p < indexCount := by
    unfold computeShuffledPermutation
    split
    · simp
    · simp only [Vector.mem_toArray_iff, Vector.mem_map]
      rintro p ⟨q, -, rfl⟩
      exact q.isLt
  exact hMem _ (Array.getElem_mem hk)

end EthCLSpecs.Proofs.Fulu
