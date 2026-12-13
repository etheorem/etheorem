import EthCLLib

/-!
# `EthCLLib.Tests.DigestSize`: the `sha` digest-size seam

Pins for `HasherTag.shaSize` and its consumer surface `sha_size`
(`EthCLLib/Spec/SigningRoot.lean`), under both hasher selectors.

Two kinds of pin sit side by side. The `example`s check that `sha_size`
elaborates at each selector, so a selector that loses its `shaSize` field
breaks the build. The `#guard`s run the hash on concrete inputs and read the
length back, so a hasher that returns a digest of another length fails here
even though the proof term still type-checks. `fastHasherTag` runs the FFI
`Sha256`; `pureHasherTag` runs the pure-Lean `Sha256Spec`.
-/

set_option autoImplicit false

open EthCLLib.Spec

namespace EthCLLib.Tests.DigestSize

/-! ## The proof surface at each selector -/

example (b : ByteArray) : (@sha fastHasherTag b).size = 32 := @sha_size fastHasherTag b
example (b : ByteArray) : (@sha pureHasherTag b).size = 32 := @sha_size pureHasherTag b

/-! ## The computed length at each selector

The empty input, a one-block input, and a 64-byte input whose padding spills
into a second block. -/

/-- The three sample inputs. -/
def samples : List ByteArray :=
  [ByteArray.empty, "abc".toUTF8, ⟨Array.replicate 64 0x61⟩]

#guard samples.all fun b => (@sha fastHasherTag b).size == 32
#guard samples.all fun b => (@sha pureHasherTag b).size == 32

/-- `native_decide` closes a concrete FFI size goal, the CLAUDE.md default for a
goal that runs `Sha256`. -/
example : (@sha fastHasherTag "abc".toUTF8).size = 32 := by native_decide

end EthCLLib.Tests.DigestSize
