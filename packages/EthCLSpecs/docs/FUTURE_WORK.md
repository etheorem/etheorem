# Future work

Deferred changes for EthCLSpecs. Each entry records what is left, why it waits, and
the shape it will take, so a later pass can pick it up whole rather than rediscover it.

## Provable indexing: what is left

The indexed reads over the three fork bodies and the framework's extracted helpers
are proof-carrying, except the reads listed under "What stays total, by design" and
`bytesToVec`. A read whose index is in range by construction carries its bound in the
term. A proof over such a read does not unfold it through an `Inhabited` default.
Two items are left. `bytesToVec` waits on two seam size facts. The write-side port
still has the element writes to convert.

### Deferred: `bytesToVec`

`bytesToVec` (`Spec/Arith.lean`) is the recorded exception among the reads. Its bound
rests on crypto and root seam facts that do not exist today. The future prerequisites
are the size facts `(SSZ.hashTreeRoot _).size = 32` and
`(CryptoBackend.aggregatePubkeys _).size = 48`. The proof-carrying form is the
one-line change to read through `b[i.val]'h` once either fact lands.

### Deferred: the write-side port

The element writes `{ state with field := state.field.set! i v }` and
`state.field.modify i f` are the counterpart of the reads, and they are port-only
work (WS-221 §7.5). SizzLean's `set!` and `modify` leave the collection unchanged
past the end, and they mask no read. The port reuses the design line below, over the
same call graph as the reads.

### What is proof-carrying now

The error model splits indexed reads three ways. A read whose index arrives from
block or external input rejects through `Except IndexError` (`sszGetIdx` / `getAt` /
`bitlistGetIdx` in `Spec/State.lean`, lifted by `liftErr`). A guarded read with an
explicit `assert (i < size)` reads the proof-carrying `xs[i]'h.down` through
`assertH`. A read whose index is in range by construction carries its bound directly,
with no default in the term. The third class covers the fork bodies and the
extracted helpers:

- **The fork-body reads** (WS-226 / WS-425 / WS-426 / WS-227 / WS-427 / WS-428): the
  committee and weighted-selection reads, the loop and fold bodies, the `size - 1`
  reads, the modulo ring reads, the `findIdx`-derived reads, and the `[i]?.getD`
  sortedness gates. The bound comes from one of three sources, in preference order:
  `assertH` where the pyspec already asserts (`computeCommittee`'s position,
  `settleBuilderPayment`'s `paymentIndex`); a refined return at a producer seam
  (`validatorIndexByPubkey?` comes back as a `Fin` over the registry length); and a
  local discharge (`Fin.isLt`, `for h : i in [0:n]`, `omega`, `.attach` membership).
- **The `Fulu/Transition.lean` reads** (WS-229): `processRandao`'s digest byte reads,
  bounded by the digest seam (`sha_size`), and `processSyncAggregate`'s
  participant-pubkey reads, bounded by `EthCLLib.Spec.Bitvector.lt_of_mem_trueIndices` (the
  `trueIndices` walk only reports positions below the bitvector's length, which
  `syncCommitteeBits` shares with `pubkeys`).
- **The extracted helpers** take their bound as a proof argument (WS-223):
  `vecSliceEq` (WS-225), `vget` (WS-230), `shiftWindow` (WS-429), and the digest
  reads `le2` / `le8` (WS-430), whose bounds rest on the seam fact
  `sha_size : (sha b).size = 32` (WS-424).

### What stays total, by design

- **The `computeDomain` domain-type read** (`Spec/SigningRoot.lean`): `getDomain`
  passes its own `domainType` parameter through, so no caller-side length bound is
  decidable where the call elaborates. Every value that reaches it is a 4-byte
  `Const.domain*` constant, so the read is in range (recorded at WS-225).
- **`applyDeltas`' delta-array reads** (`Fulu/EpochProcessing.lean`, inherited by
  Gloas and Heze): `rewards[i]!` / `penalties[i]!` over `Array.replicate
  state.validators.size` arrays. The producers fill the arrays through `setAt` inside
  a loop, so a refined return needs a loop invariant the body cannot discharge
  locally, and the reads' bound also needs `increaseBalance` / `decreaseBalance` to
  keep `validators.size` across calls. The reads keep the documented total form and
  are recorded here.
- **`processProposerLookahead`'s fill read** (`newProposers[k.val]!`, same file): the
  fill's offset runs below one epoch, but no bound source carries the proof in the
  body. The producer's one-per-slot length lives in the theorem
  `getBeaconProposerIndices_size` (`Proofs/Fulu/EpochProcessing.lean`), which the
  body cannot cite across the import cycle, and `getBeaconProposerIndices` returns
  an `Array` with no length in its type. The theorem is the recorded justification,
  and the read stays total.
- **`Option.getD` config and metadata defaults**: `cmeta.forkEpoch.getD 0` (Gloas
  and Heze `Interface.lean`; the config field is an `Option` and `0` is the pyspec's
  unset-fork default) and `cond.raw.reprint.getD "assertion"` (`Spec/Assert.lean`;
  the assert descriptor's metadata fallback). A missing value supplies the default.
- **Map-lookup defaults**: the `FcMap` total-read definition (`Spec/FiniteMap.lean`)
  and the Heze fork-choice `.get(key, FcMap.empty)` sites (`Heze/ForkChoice.lean`):
  the pyspec's `dict.get(key, default)` shape, total by design.

Everything else the sweep matches is comment text, proof-side (`EthCLSpecs/Proofs/`)
citations of the proof-carrying reads, the `PySpecTests` harness (out of scope by
design), or a name match with no read on the line: the sweep's `getD` pattern hits
every `getDomain` call site and the proof-carrying `vget` definition, which index
nothing at those positions.

### The invariant lemmas, recorded for the port's write-side pass

Two invariants are recorded here as material for that pass:
`getActiveValidatorIndices` returns in-range indices (`∀ vi ∈ result,
vi.toPlainNat < state.validators.size`), and the parallel-length invariant
`state.balances.size = state.validators.size`. WS-223 left both unstated: their
read-side consumers raise where the pyspec raises, and the helpers' bounds follow
from their definitions, so no in-scope consumer exists. The write-side pass, where
element writes meet the same call graph, is their consumer.

### The design line: Approach A and Approach B

The two shapes for threading a bound stay the reference for later work on the same
call graph, and the spec bodies cite them by name:

- **Approach A: a proof parameter.** A query that reads `validators[i]` for `i` drawn
  from `indices` takes the bound as an optional proof, Lean's `autoParam`. The cost
  lands at the callers, and the way to make most call sites free is the small set of
  invariant lemmas above, registered for `grind` / `aesop`.
- **Approach B: a refined index-list or return type (preferred).** Bundle the proof
  into the type at the producer, so the proof moves with the data and consumers
  carry no obligation. `validatorIndexByPubkey?`'s `Fin state.validators.size`
  result is the example. It changes the producer's signature once instead of
  restating the invariant at every consumer.

Both rest on the same constraint: land the change whole, with no interim `sorry`.
`just lint` gates `sorry`, so a proof obligation opens and closes in the same
change.
