# Future work

Deferred changes for EthCLSpecs. Each entry records what is left, why it waits, and
the shape it will take, so a later pass can pick it up whole rather than rediscover it.

## Provable indexing for the remaining total reads

Closed by the WS-224 epic (thirteen serial stages, WS-424 through WS-229). Every total
indexed read in the three fork bodies and the framework's extracted helpers whose index
is in range by construction now carries its proof, so no proof over the spec unfolds a
read through an `Inhabited` default. This section records the post-pass state: what
converted, what stays total by design and why, and the design line a later pass (the
write-side port) reuses. It schedules nothing.

### What converted

The error model splits indexed reads three ways. A read whose index arrives from block
or external input rejects through `Except IndexError` (`sszGetIdx` / `getAt` /
`bitlistGetIdx` in `Spec/State.lean`, lifted by `liftErr`); a guarded read with an
explicit `assert (i < size)` reads the proof-carrying `xs[i]'h.down` through `assertH`;
and a read whose index is in range by construction carries its bound directly, with no
default in the term. That third class is the one this epic converted:

- **Fork-body reads** (stages 3–9, WS-226 / WS-425 / WS-426 / WS-227 / WS-427 / WS-228 /
  WS-428): the committee and weighted-selection reads, the loop and fold bodies, the
  `size - 1` reads, the modulo ring reads, the `findIdx`-derived reads, and the
  `[i]?.getD` sortedness gates. The conversion picks the source of the bound in the
  epic's rule-4 order: `assertH` where the pyspec already asserts (`computeCommittee`'s
  position, `settleBuilderPayment`'s `paymentIndex`), a refined return at a producer seam
  (`validatorIndexByPubkey?` comes back as a `Fin` over the registry length), and local
  discharges (`Fin.isLt`, `for h : i in [0:n]`, `omega`, `.attach` membership) elsewhere.
- **The two close-out reads** (WS-229): `processRandao`'s digest byte reads, bounded by
  the stage-1 digest seam, and `processSyncAggregate`'s participant-pubkey reads, bounded
  by `EthCLLib.Spec.lt_of_mem_trueIndices` (the `trueIndices` walk only reports positions
  below the bitvector's length, which `syncCommitteeBits` shares with `pubkeys`).
- **The extracted helpers** dropped the `Inhabited`-default contract and take their
  bound as a proof argument (Leo's decision, WS-223): `vecSliceEq` (WS-225), `vget`
  (WS-230), `shiftWindow` (WS-429), and the digest reads `le2` / `le8` (WS-430), whose
  bounds rest on the WS-424 seam fact `sha_size : (sha b).size = 32`.

The whole pass landed with no interim `sorry` and no behavior change: a read that was in
range reads the same element, a raising read still raises, and the conformance suite,
the `#guard` checks, and the proof-coverage report stayed green at every merge.

### What stays total, by design

- **The element writes** `{ state with field := state.field.set! i v }` and
  `state.field.modify i f` — the total reads' twin, and port-only work (WS-221 §7.5),
  so out of scope here. SizzLean's `set!` and `modify` leave the collection unchanged
  past the end; they are total by design, and they mask no read.
- **`bytesToVec`** (`Spec/Arith.lean`) — the recorded exception. Its bound rests on
  crypto/root seam facts that do not exist today; the future prerequisites are the size
  facts `(SSZ.hashTreeRoot _).size = 32` and `(CryptoBackend.aggregatePubkeys _).size
  = 48`, and the proof-carrying form is the one-line change to read through
  `b[i.val]'h` once either lands.
- **The `computeDomain` domain-type read** (`Spec/SigningRoot.lean`) — `getDomain`
  passes its own `domainType` parameter through, so no caller-side length bound is
  decidable where the call elaborates. Every value that reaches it is a 4-byte
  `Const.domain*` constant, so the read is in range (recorded at WS-225).
- **`applyDeltas`' delta-array reads** (`Fulu/EpochProcessing.lean`, inherited by Gloas
  and Heze) — `rewards[i]!` / `penalties[i]!` over `Array.replicate state.validators.size`
  arrays. The producers fill the arrays through `setAt` inside a loop, so a refined
  return needs a loop invariant the body cannot discharge locally, and the reads' bound
  also needs `increaseBalance` / `decreaseBalance` to keep `validators.size` across
  calls. The documented total form was accepted at the WS-427 attempt-1 review, and the
  reads are recorded here rather than converted.
- **`processProposerLookahead`'s fill read** (`newProposers[k.val]!`, same file) — the
  fill's offset runs below one epoch, but no rule-4 source carries the bound in the
  body: the producer's one-per-slot length lives in the theorem
  `getBeaconProposerIndices_size` (`Proofs/Fulu/EpochProcessing.lean`), which the body
  cannot cite across the import cycle, and `getBeaconProposerIndices` returns an `Array`
  with no length in its type. The theorem is the recorded justification; the read stays
  total.
- **`Option.getD` config and metadata defaults** — `cmeta.forkEpoch.getD 0` (Gloas and
  Heze `Interface.lean`; the config field is an `Option` and `0` is the pyspec's
  unset-fork default) and `cond.raw.reprint.getD "assertion"` (`Spec/Assert.lean`; the
  assert descriptor's metadata fallback). A missing value means a default, not an
  out-of-range index.
- **Map-lookup defaults** — the `FcMap` total-read definition (`Spec/FiniteMap.lean`)
  and the Heze fork-choice `.get(key, FcMap.empty)` sites (`Heze/ForkChoice.lean`): the
  pyspec's `dict.get(key, default)` shape, total by design.

Everything else the close-out sweep matched is comment text, proof-side
(`EthCLSpecs/Proofs/`) citations of the converted reads, the `PySpecTests` harness
(out of scope per the epic's rule 3), or a name match with no read on the line: the
sweep's `getD` pattern hits every `getDomain` call site and the proof-carrying `vget`
definition, which index nothing at those positions.

### The invariant lemmas stay recorded, as port write-side material

The two invariants an earlier draft of this section named — `getActiveValidatorIndices`
returns in-range indices (`∀ vi ∈ result, vi.toPlainNat < state.validators.size`) and
the parallel-length invariant `state.balances.size = state.validators.size` — were not
stated in this epic (decided in WS-223, Leo's rule): their read-side consumers raise
where the pyspec raises, and the helpers' bounds are structural, not state invariants,
so no in-scope consumer exists. They remain recorded as material for the WS-221 port's
write-side pass, where element writes meet the same call graph.

### The design line, kept for the write-side pass

The two shapes this epic used for threading a bound stay the reference for later work
on the same call graph, and the spec bodies cite them by name:

- **Approach A: a proof parameter.** A query that reads `validators[i]` for `i` drawn
  from `indices` takes the bound as an optional proof, Lean's `autoParam`. The cost
  lands at the callers, and the way to make most call sites free is the small set of
  invariant lemmas above, registered for `grind` / `aesop`.
- **Approach B: a refined index-list or return type (preferred).** Bundle the proof into
  the type at the producer — `validatorIndexByPubkey?`'s `Fin state.validators.size` is
  the landed example — so the proof moves with the data and consumers carry no
  obligation. It changes the producer's signature once instead of restating the
  invariant at every consumer.

Both rest on the same constraint the epic ran under: land it whole, with no interim
`sorry` — `just lint` gates `sorry`, so a proof obligation opens and closes in the same
change. The epic showed the constraint is workable at every scale this spec needs.
