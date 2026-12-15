import EthCLSpecs.Fulu.Registry

/-!
# `EthCLSpecs.Proofs.Fulu.Registry`: the pubkey scan finds the first match, in range

The pyspec resolves a pubkey to its registry position with `validator_pubkeys.index(pubkey)`,
which returns the first position whose pubkey matches, and raises `ValueError` when none does.

`validatorIndexByPubkey?` (`Fulu/Registry.lean:73-75`) runs the same scan through Lean core's
`Array.findFinIdx?` and returns the position as a `Fin state.validators.size`, so the result
type carries the registry bound. A miss is `none`, and each caller decides what the pyspec's
`ValueError` becomes at its own site.

`validatorIndexByPubkey?_map_val` states the contract: the plain position is the one
`findIdx?` returns over the registry. So the bounded return changes the type and keeps the
position. The two supporting lemmas spell out what a hit and a miss mean, without `findIdx?`.
A hit is a validator with the pubkey, with no match before it. A miss means that no validator
carries the pubkey.

The comparison is the `BEq` on `BLSPubkey` the body uses, so the statements keep the `==` form.

Gloas and Heze inherit `validatorIndexByPubkey?` as separate constants, and these theorems say
nothing about those.
-/

set_option autoImplicit false

namespace EthCLSpecs.Proofs.Fulu

open EthCLSpecs.Fulu (Preset BeaconState BLSPubkey validatorIndexByPubkey?)

/-- `validatorIndexByPubkey?`'s whole contract: forgetting the bound gives the plain position
of the `findIdx?` scan, the first validator whose pubkey equals `pk`
(`validator_pubkeys.index(pubkey)`). The bound comes from the result type. -/
@[characterizes EthCLSpecs.Fulu.validatorIndexByPubkey?]
theorem validatorIndexByPubkey?_map_val [Preset] :
    ∀ (state : BeaconState) (pk : BLSPubkey),
      (validatorIndexByPubkey? state pk).map Fin.val
        = state.validators.findIdx? (·.pubkey == pk) := by
  intro state pk
  unfold validatorIndexByPubkey?
  exact Array.findIdx?_eq_map_findFinIdx?_val.symm

/-- A hit names a validator whose pubkey equals `pk`, and no validator before it matches. -/
theorem validatorIndexByPubkey?_eq_some_iff [Preset] :
    ∀ (state : BeaconState) (pk : BLSPubkey) (i : Fin state.validators.size),
      validatorIndexByPubkey? state pk = some i ↔
        (state.validators[i].pubkey == pk) = true ∧
          ∀ (j : Fin state.validators.size), j < i → (state.validators[j].pubkey == pk) = false := by
  intro state pk i
  unfold validatorIndexByPubkey?
  simp only [Array.findFinIdx?_eq_some_iff, Bool.not_eq_true]
  rfl

/-- A miss means that no validator carries `pk`. -/
theorem validatorIndexByPubkey?_eq_none_iff [Preset] :
    ∀ (state : BeaconState) (pk : BLSPubkey),
      validatorIndexByPubkey? state pk = none ↔
        ∀ v ∈ state.validators.toArray, (v.pubkey == pk) = false := by
  intro state pk
  unfold validatorIndexByPubkey?
  simp only [Array.findFinIdx?_eq_none_iff, Bool.not_eq_true]

end EthCLSpecs.Proofs.Fulu
