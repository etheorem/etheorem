import SizzLean.Hasher.Sha256
import SizzLean.Hasher.Sha256Spec
import SizzLean.Hasher.Sha256Equiv
import LeanSha256.Core

/-!
# `SizzLean.Hasher.DigestSize`: both shipping hashers return 32 bytes

The `Hasher` class types `hash` as `ByteArray → ByteArray`, so the class
itself says nothing about the digest length. A caller that indexes into a
digest (a byte read at a position below 32) needs the length as a fact.
This file states it for the two shipping instances:

* `sha256Spec_hash_size`: the pure-Lean `Sha256Spec` instance delegates to
  `LeanSha256.hash`, so `LeanSha256.hash_size_eq_32` closes the goal with no
  axiom.
* `sha256_hash_size`: the FFI `Sha256` instance delegates to
  `LeanHazmat.Sha256.sha256Hash`, an `@[extern]` opaque with no size theorem
  of its own. The named axiom `sha256Hash_eq_spec` rewrites it to
  `LeanSha256.hash`, and the same size theorem closes the goal.

`#print axioms sha256_hash_size` lists all three SHA-256 axioms. The proof
uses only `sha256Hash_eq_spec`. The statement names the `Hasher Sha256`
instance, and that instance's `batchCombine_eq` field already cites
`sha256Combine_eq_spec` and `sha256BatchCombine_eq_spec`.

The two statements stay apart from the instances so the instance files keep
one job each, and so the one axiom use sits in a file whose name says why.
-/

set_option autoImplicit false

namespace SizzLean.Hasher

/-- The pure-Lean hasher returns a 32-byte digest on every input.

`Hasher.hash (H := Sha256Spec)` unfolds to `LeanSha256.hash` through the
instance in `Sha256Spec.lean`, so the `LeanSha256` size theorem is the proof
term as it stands. No axiom. -/
theorem sha256Spec_hash_size (b : ByteArray) :
    (Hasher.hash (H := Sha256Spec) b).size = 32 :=
  LeanSha256.hash_size_eq_32 b

/-- The FFI hasher returns a 32-byte digest on every input.

`Hasher.hash (H := Sha256)` unfolds to the `@[extern]` opaque
`LeanHazmat.Sha256.sha256Hash`, which the kernel cannot see into. The proof
rewrites it to `LeanSha256.hash` with the named axiom `sha256Hash_eq_spec`
(`Sha256Equiv.lean`), the empirical claim that the OpenSSL shim computes
NIST SHA-256, and then reuses the pure-Lean size theorem. `#print axioms`
on this theorem also lists `sha256Combine_eq_spec` and
`sha256BatchCombine_eq_spec`, which enter through the instance's
`batchCombine_eq` field. -/
theorem sha256_hash_size (b : ByteArray) :
    (Hasher.hash (H := Sha256) b).size = 32 := by
  show (LeanHazmat.Sha256.sha256Hash b).size = 32
  rw [sha256Hash_eq_spec]
  exact LeanSha256.hash_size_eq_32 b

end SizzLean.Hasher
