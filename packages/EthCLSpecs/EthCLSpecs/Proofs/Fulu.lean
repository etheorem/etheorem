import EthCLSpecs.Proofs.Fulu.Balances
import EthCLSpecs.Proofs.Fulu.Codec
import EthCLSpecs.Proofs.Fulu.Committees
import EthCLSpecs.Proofs.Fulu.EpochProcessing
import EthCLSpecs.Proofs.Fulu.Registry
import EthCLSpecs.Proofs.Fulu.Run

/-!
# `EthCLSpecs.Proofs.Fulu`: the Fulu fork's theorems (index)

Every theorem about an `EthCLSpecs.Fulu` declaration, one module per subject. The directory
mirrors `EthCLSpecs/Fulu/`. A fork elaborates its own constant for every declaration, inherited
ones included. A theorem here is about the Fulu constant. `increaseBalance` is the case that
shows it. Gloas and Heze inherit it, and each inheritance is a separate constant these theorems
leave untouched.

Every declaration here sits in the `EthCLSpecs.Proofs.Fulu` namespace.

Re-exports:

* `EthCLSpecs.Proofs.Fulu.Run`: `FuluRun`, the state-transition monad every Fulu proof in this
  directory pins its theorems to.
* `EthCLSpecs.Proofs.Fulu.Balances`: `increaseBalance` and `decreaseBalance`, each with an exact
  run equation and an out-of-range reject, plus `increaseBalance`'s overflow reject and its
  exact stored sum, and `decreaseBalance`'s truncating difference.
* `EthCLSpecs.Proofs.Fulu.Codec`: the `BasicSupported` gate by kernel `decide`, roundtrip, and
  non-malleability (`serialize_injective`) for `BeaconState`, `BeaconBlockBody`, `BeaconBlock`,
  and `SignedBeaconBlock` at the two shipped presets.
* `EthCLSpecs.Proofs.Fulu.Committees`: `computeShuffledPermutation` returns one position per
  index, and every position is below the index count.
* `EthCLSpecs.Proofs.Fulu.EpochProcessing`: `getBeaconProposerIndices` returns one proposer
  per slot, the length the proposer-lookahead refill's guarded fill read leans on.
* `EthCLSpecs.Proofs.Fulu.Registry`: `validatorIndexByPubkey?` returns the position of the
  `findIdx?` scan, the first validator with the pubkey, and its result type carries the
  registry bound.
-/
