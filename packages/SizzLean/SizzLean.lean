import SizzLean.Repr.Class
import SizzLean.Repr.Instances
import SizzLean.Repr.Deriving
import SizzLean.Spec.SSZError
import SizzLean.Spec.GeneralizedIndex
import SizzLean.Hasher.Class
import SizzLean.Hasher.Sha256
import SizzLean.Hasher.Sha256Spec
import SizzLean.Hasher.Sha256Equiv
import SizzLean.Hasher.Sha256Batch
import SizzLean.Hasher.DigestSize
import SizzLean.Cache.MerkleTree.HashCons
import SizzLean.Cache.TreeBacked
import SizzLean.Cache.Box
import SizzLean.Cache.Update
-- Keep these proof modules on SizzLean's native plugin graph; see module note below.
import SizzLean.Proofs.SSZListPush
import SizzLean.Proofs.SSZListGetElem
import SizzLean.Proofs.SSZListSet
import SizzLean.Proofs.ProgressiveListSet
import SizzLean.Proofs.CollectionModify
import SizzLean.Proofs.ProgressiveListPush
import SizzLean.Proofs.ProgressiveListMap
import SizzLean.Proofs.UncachedBox
import SizzLean.Proofs.Merkle.Gindex
import SizzLean.Proofs.Merkle.Opening

/-!
# `SizzLean`: library root

This file is the umbrella import. The re-exports above are the
library's *public surface*, names a user is expected to write in
their own code. They map one-to-one onto the sections of
[`MANUAL.md`](../MANUAL.md).

The plain surface comes first, and it is complete on its own. A user
holds a plain `T` with `[SSZRepr T]`. Reads are field projections,
writes are record updates, and the collection types add `set!`,
`modify` and `push?`. `SSZ.serialize`, `SSZ.deserialize` and
`SSZ.hashTreeRoot` are the wire format and the root. The `Cache/`
modules are optional: they add the box and the cached Merkle tree
for code that roots a large value many times.

* `Repr/Class`, `Repr/Instances`, `Repr/Deriving`: the `SSZRepr`
  class with the `SSZ.serialize` / `SSZ.deserialize` /
  `SSZ.hashTreeRoot` wrappers, the built-in field-type instances
  (`Bool`, `UIntN`, `BitVec 128/256`, `Vector`, `SSZList`,
  `Bitvector`, `Bitlist`, `ProgressiveList`, `ProgressiveBitlist`)
  with their `set!` / `modify` / `push?` helpers, and the
  `deriving SSZRepr` handler (`@[sizzlean_progressive]` emits a
  progressive container).
* `Spec/SSZError`: the deserialise-error sum returned by
  `SSZ.deserialize`.
* `Hasher/Class`, `Hasher/Sha256`, `Hasher/Sha256Spec`: the
  `Hasher` typeclass and its two shipping instances. The FFI
  `Sha256` instance delegates to the `LeanHazmatSha256` package
  (`LeanHazmat.Sha256.sha256Hash` / `sha256Combine`); the bindings
  themselves no longer live in SizzLean (packages/hazmat/docs/ARCHITECTURE.md
  §9), only the typeclass glue.
* `Hasher/Sha256Batch`: the pure-Lean reference
  (`sha256BatchCombineSpec`) and the `sha256BatchCombine_eq_spec`
  axiom for the FFI batched sibling-combine
  (`LeanHazmat.Sha256.sha256BatchCombine`).
* `Hasher/Sha256Equiv`: the named FFI ≡ pure-Lean equivalence
  axioms (`sha256Hash_eq_spec`, `sha256Combine_eq_spec`;
  `sha256BatchCombine_eq_spec` lives next to the reference def in
  `Sha256Batch`), rewrite-targets for proofs that need FFI hashes to
  reduce. The SizzLean-side trust-boundary inventory is recoverable
  via `grep -rEn '^axiom '` over `packages/SizzLean` (the `@[extern]`
  bindings live in `packages/hazmat/LeanHazmatSha256`).
* `Hasher/DigestSize`: the 32-byte digest length of both shipping
  instances (`sha256Spec_hash_size`, axiom-free; `sha256_hash_size`,
  proved through `sha256Hash_eq_spec`).
* `Cache/TreeBacked` (optional, the cache-only mode): `CachedSSZ`,
  the cached-only one-flavour type, with `CachedSSZ.ofValue` and
  `CachedSSZ.hashTreeRoot`.
* `Cache/Box` (optional, the box mode): `SSZ.Box`, the closed union
  of cached + uncached flavours, plus the four smart constructors
  `SSZ.FastBox`, `SSZ.PureBox`, `SSZ.CachedBox`, `SSZ.UncachedBox`.
* `Cache/Update`: the `sszGet` / `sszUpdate` macros, the read and
  write syntax of the two cache modes.

Internal modules (the spec universe `SSZType` with its
serialise/deserialise/hashTreeRoot operations, the proof artefacts
in `Proofs/`, the Merkle-tree machinery in `Cache/MerkleTree/`,
the `UncachedSSZ` structure that backs `SSZ.PureBox` /
`SSZ.UncachedBox`) are *transitively* pulled in via the public
files above and remain importable by qualified path for advanced
uses or by sibling packages (`EthCLSpecs` reaches into
`Spec/Serialize` etc. directly from its `deriving SSZRepr`
handler infrastructure). They are deliberately not listed here so
this file reads as the user's mental model of the library.

The `Proofs/*` modules imported above are in this file to keep their
native initializers in SizzLean's precompiled plugin. Their current EthCLSpecs
consumers reach them by a qualified-path import; without these root imports, Lake
emits the `.olean` but omits the module from the native plugin graph, causing
plugin resolution to fail at runtime (`undefined symbol: initialize_SizzLean_…`).
Any further `Proofs/` module that a sibling package imports needs the same line.

Acceptance / property-test gates live in a separate `lean_lib`
(`SizzLeanTests`); the default `lake build` skips them and they
fire via `lake build SizzLeanTests` (or `just sizzlean-test`).
-/
