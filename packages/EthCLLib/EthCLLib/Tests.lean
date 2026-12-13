import EthCLLib.Tests.InheritanceReplay
import EthCLLib.Tests.ReplayChild
import EthCLLib.Tests.ForkScoping
import EthCLLib.Tests.TierMerge
import EthCLLib.Tests.CryptoBackendSpike
import EthCLLib.Tests.ContainerForm
import EthCLLib.Tests.LineageGapCheck
import EthCLLib.Tests.FrameworkUtils
import EthCLLib.Tests.ErrorClassify
import EthCLLib.Tests.PreambleSection
import EthCLLib.Tests.CLUintLit
import EthCLLib.Tests.CLUintArith
import EthCLLib.Tests.CLIntArith
import EthCLLib.Tests.CLTotalArith
import EthCLLib.Tests.CLArithLaws
import EthCLLib.Tests.CLCheckedElab
import EthCLLib.Tests.CLIndex
import EthCLLib.Tests.CLAuthoring
import EthCLLib.Tests.CLInheritChecked
import EthCLLib.Tests.DigestSize

/-!
# `EthCLLib.Tests`: framework self-tests

Lean-internal unit tests for what the framework owns, written as `#guard` /
`native_decide` / `example` so they are checked at build (`lake build
EthCLLibTests`). Distinct from the `pytest-xdist` pyspec harness, which runs
the upstream vectors. See `FRAMEWORK_ARCHITECTURE.md` §14.

The tests live under `EthCLLib/Tests/` (namespace `EthCLLib.Tests.*`), built as
their own `lean_lib` and excluded from the shipped `EthCLLib` library, which
globs only its own root (`SPECS_ARCHITECTURE.md` §3.6).
-/
