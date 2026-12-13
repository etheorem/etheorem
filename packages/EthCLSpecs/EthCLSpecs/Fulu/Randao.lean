import EthCLSpecs.Fulu.Signing

/-!
# `EthCLSpecs.Fulu.Randao`: the RANDAO mix accessor (load order row 22)

`get_randao_mix(state, epoch)` = `state.randao_mixes[epoch % EPOCHS_PER_HISTORICAL_VECTOR]`.
A monadic accessor over the threaded state.
-/

set_option autoImplicit false

open EthCLLib.Spec

namespace EthCLSpecs.Fulu

state_section

/-- `get_randao_mix(state, epoch)`. The modulo is the pyspec's checked `Epoch` operation, so
it binds (`SPEC_ARITHMETIC.md` §4.3). `CLUint64.modFin` raises where `%` raises and returns
the remainder as a `Fin` below `EPOCHS_PER_HISTORICAL_VECTOR`, the length of
`state.randao_mixes`, so the read carries its bound (§4.5). -/
forkdef getRandaoMix (epoch : Epoch) : StateTransition Bytes32 := do
  let state ← get
  let idx ← CLUint64.modFin epoch Const.epochsPerHistoricalVectorC
  -- The divisor view's plain value is the vector length (`ofNatLT_toPlainNat`).
  return state.randaoMixes[idx.val]'(by
    simpa [Const.epochsPerHistoricalVectorC, CLUint64.ofNatLT_toPlainNat] using idx.isLt)

end

end EthCLSpecs.Fulu
