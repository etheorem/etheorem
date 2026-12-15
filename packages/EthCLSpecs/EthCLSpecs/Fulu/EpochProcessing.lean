import EthCLSpecs.Fulu.Deposits

/-!
# `EthCLSpecs.Fulu.EpochProcessing`: epoch-transition substeps (load order row 31)

The `process_epoch` substeps: justification and finalization, inactivity updates, rewards
and penalties, registry updates, slashings, the pending-deposit and pending-consolidation
queues, effective-balance updates, the period resets (`process_slashings_reset`,
`process_randao_mixes_reset`, `process_eth1_data_reset`), the historical summaries, the
participation-flag rotation, the sync-committee updates, and the proposer lookahead.
`processEpoch` in `Transition` runs them in the Fulu order.

Each is a `forkdef StateTransition Unit`, driven in isolation by the
`epoch_processing/<handler>` vector format.
-/

set_option autoImplicit false

open EthCLLib.Spec

namespace EthCLSpecs.Fulu

state_section
-- `processRegistryUpdates` exits validators (churn) using `[Config]` churn constants;
-- `processSyncCommitteeUpdates` aggregates pubkeys through `[CryptoBackend]`. Both
-- seams come from `state_section` and attach only to the substeps that use them.

/-! ## Justification & finalization -/

/-- The justification-bits + checkpoint update, given the three target balances.
The two-thirds tests are the pyspec's `get_total_balance(state, indices) * 3 >=
total_active_balance * 2` pairs: checked `Gwei` products, each bound where the
pyspec forms it (left operand first, then the active balance's). A `Nat`
narrowing would hide the product's own range raise near `2^64`
(`SPEC_ARITHMETIC.md` §6). -/
forkdef weighJustificationAndFinalization (totalActive prevTarget currTarget : Gwei) :
    StateTransition Unit := do
  let state ← get
  let prevEpoch := previousEpochOf state
  let currEpoch := currentEpochOf state
  -- Evaluation order is Python's: each target's product forms in its own `if`
  -- condition, the root read only in the branch, so the current-epoch product
  -- forms after the previous branch's root read. A `Nat` narrowing would hide
  -- the product's own range raise near `2^64` (`SPEC_ARITHMETIC.md` §6).
  let prevScaled ← prevTarget * 3
  let activeScaled ← totalActive * 2
  let justifyPrev := prevScaled ≥ activeScaled
  let prevRoot ← if justifyPrev then getBlockRoot state prevEpoch else pure default
  let currScaled ← currTarget * 3
  let justifyCurr := currScaled ≥ activeScaled
  let currRoot ← if justifyCurr then getBlockRoot state currEpoch else pure default
  -- The checkpoints the finalization tests read are the ones the shift-and-justify write
  -- started from, so they are captured before it lands.
  let oldPrev := state.previousJustifiedCheckpoint
  let oldCurr := state.currentJustifiedCheckpoint

  -- Shift the bit window, then justify the previous and current epochs that reached
  -- a two-thirds target supermajority.
  modifyState fun state => Id.run do
    let mut state := state
    state := { state with
      previousJustifiedCheckpoint := oldCurr,
      justificationBits := { data := state.justificationBits.data <<< 1 } }
    if justifyPrev then
      state := { state with
        currentJustifiedCheckpoint := { epoch := prevEpoch, root := prevRoot },
        justificationBits := bitSet state.justificationBits 1 true }
    if justifyCurr then
      state := { state with
        currentJustifiedCheckpoint := { epoch := currEpoch, root := currRoot },
        justificationBits := bitSet state.justificationBits 0 true }
    return state

  -- Finalize on the four supermajority-link bit patterns. Python tests them in order
  -- against the updated bits, forming each `old.epoch + k` only once its bit conjuncts
  -- pass, so every sum binds inside its own branch (`SPEC_ARITHMETIC.md` §4.3), and a
  -- later match overwrites an earlier one.
  let bits := (← get).justificationBits
  let fin3 ← if bitGet bits 1 && bitGet bits 2 && bitGet bits 3 then
    (do let sum ← oldPrev.epoch + 3; pure (sum == currEpoch))
  else pure false
  let fin2 ← if bitGet bits 1 && bitGet bits 2 then
    (do let sum ← oldPrev.epoch + 2; pure (sum == currEpoch))
  else pure false
  let fin3c ← if bitGet bits 0 && bitGet bits 1 && bitGet bits 2 then
    (do let sum ← oldCurr.epoch + 2; pure (sum == currEpoch))
  else pure false
  let fin2c ← if bitGet bits 0 && bitGet bits 1 then
    (do let sum ← oldCurr.epoch + 1; pure (sum == currEpoch))
  else pure false
  let mut finalized : Option Checkpoint := none
  if fin3 then finalized := some oldPrev
  if fin2 then finalized := some oldPrev
  if fin3c then finalized := some oldCurr
  if fin2c then finalized := some oldCurr
  if let some cp := finalized then
    modifyState fun state => { state with finalizedCheckpoint := cp }

/-- `process_justification_and_finalization`. -/
forkdef processJustificationAndFinalization : StateTransition Unit := do
  let state ← get
  -- `get_current_epoch(state) <= GENESIS_EPOCH + 1`: the sum is the checked `Epoch` add.
  let genesisPlusOne ← Const.genesisEpoch + 1
  if currentEpochOf state ≤ genesisPlusOne then pure ()
  else
    -- `fulu/minimal.py:1725-1733`: both index sets, then the three totals, in this order;
    -- each can raise `IndexError` on a registry read.
    -- `TIMELY_TARGET_FLAG_INDEX` is the pin's checked `Uint64(1)`; the flag-index
    -- parameter is the pyspec's plain `int`, and the mask exponent reads the checked
    -- constant through its plain value, so the call projects it (`SPEC_ARITHMETIC.md` §4.5).
    let prevIdx ← liftErr (getUnslashedParticipatingIndices state Const.timelyTargetFlagIndex.toPlainNat (previousEpochOf state))
    let currIdx ← liftErr (getUnslashedParticipatingIndices state Const.timelyTargetFlagIndex.toPlainNat (currentEpochOf state))
    let totalActive ← liftErr (getTotalActiveBalance state)
    let prevTotal ← liftErr (getTotalBalance state prevIdx)
    let currTotal ← liftErr (getTotalBalance state currIdx)
    weighJustificationAndFinalization totalActive prevTotal currTotal

/-! ## Inactivity -/

/-- `process_inactivity_updates` (`fulu/mainnet.py:4537-4554`): a timely-target voter's score
drops by one, any other eligible validator's rises by `INACTIVITY_SCORE_BIAS`, and outside a
leak every score drops by `INACTIVITY_SCORE_RECOVERY_RATE`. Both drops are the spec's
`saturating_sub`, floored at zero. The leak check sits inside the loop, after the score
update, at its pinned position: `is_in_inactivity_leak` reads `finalized_checkpoint.epoch`
against `previous_epoch`, so binding it before the loop would raise the delay's checked
subtraction on states the loop never inspects (an empty eligible set succeeds in Python).

The pyspec forms `get_unslashed_participating_indices` inside the loop, once per eligible
index, after the eligible set. The loop never writes a field that set reads, so every
evaluation returns the same set or raises the same fault; the body forms it on the first
iteration and reuses it. An empty eligible set therefore never reads the participation
list, as in Python. `state.inactivity_scores[index]` is a raising list read. -/
forkdef processInactivityUpdates : StateTransition Unit := do
  let state ← get
  if currentEpochOf state == Const.genesisEpoch then pure ()
  else
    let eligible ← getEligibleValidatorIndices state

    let mut state := state
    let mut matchingTarget : Option (Array ValidatorIndex) := none
    for vi in eligible do
      let matching ← match matchingTarget with
        | some m => pure m
        | none => liftErr (getUnslashedParticipatingIndices state Const.timelyTargetFlagIndex.toPlainNat
            (previousEpochOf state))
      matchingTarget := some matching
      -- The score is a checked `Gwei`: `saturating_sub` floors at zero (the
      -- spec's own guard), and `+= INACTIVITY_SCORE_BIAS` is the checked add,
      -- bound in the branch that forms it; the write is the plain store of the
      -- value the monadic block computed.
      let cur ← sszGetIdx state.inactivityScores vi
      let cur ← if matching.contains vi then pure (cur.saturatingSub 1)
                else cur + Const.inactivityScoreBias
      -- `is_in_inactivity_leak` runs here, after the score update, per validator.
      let leak ← isInInactivityLeak state
      let cur := if !leak then cur.saturatingSub Const.inactivityScoreRecoveryRate else cur
      -- `toPlainNat`: the raising read above proved `vi` in range for this list. The
      -- old score is already bound as `cur`, so the write ignores the old element.
      state := { state with inactivityScores := state.inactivityScores.set! vi.toPlainNat cur }
    set state

/-! ## Rewards & penalties -/

/-- `get_flag_index_deltas` for one flag: `(rewards, penalties)` per validator
(`fulu/mainnet.py:4445-4471`). Returns `Except StateTransitionError` because
`getBaseReward` does; a bad validator index rejects rather than masking. The
increments, the reward numerator, the divisor, and each `+=` are the checked
`Gwei` chain, bound where the pyspec assigns it (`SPEC_ARITHMETIC.md` §4.3's
worked example). The leak check sits in the unslashed-participating branch, after
`getBaseReward`, at its pinned position: an eligible set that never enters that
branch never calls `is_in_inactivity_leak`, so its fault cannot fire where Python
succeeds. The flag index is the refined `Fin 3`: every caller passes one of the
three `PARTICIPATION_FLAG_WEIGHTS` positions, and the refined argument carries
the bound its weight read needs. -/
forkdef getFlagIndexDeltas (state : State) (flagIndex : Fin 3) :
    Except StateTransitionError (Array Gwei × Array Gwei) := do
  let n := state.validators.size
  let mut rewards := Array.replicate n (0 : Gwei)
  let mut penalties := Array.replicate n (0 : Gwei)

  let prevEpoch := previousEpochOf state
  -- `flagIndex.val`: the pyspec's plain `int` flag index; the refined `Fin 3` carries the
  -- bound.
  let unslashed ← getUnslashedParticipatingIndices state flagIndex.val prevEpoch
  -- The weights list has one entry per flag, three in all, so the refined flag index
  -- bounds the read.
  let weight := Const.participationFlagWeights[flagIndex.val]'(by
    simp [Const.participationFlagWeights])
  let unslashedBalance ← getTotalBalance state unslashed
  let unslashedIncrements ← unslashedBalance / Const.effectiveBalanceIncrementG
  let activeBalance ← getTotalActiveBalance state
  let activeIncrements ← activeBalance / Const.effectiveBalanceIncrementG

  for vi in ← getEligibleValidatorIndices state do
    let baseReward ← getBaseReward state vi
    if unslashed.contains vi then
      -- `is_in_inactivity_leak` runs here, after `get_base_reward`, and only for
      -- an unslashed participating validator.
      let leak ← isInInactivityLeak state
      if !leak then
        let rewardNumerator ← baseReward * weight * unslashedIncrements
        -- `rewards[index] += …` reads the element before it forms the right side.
        let previousReward ← liftErr (getAt rewards vi)
        let rewardDelta ← rewardNumerator / (activeIncrements * Const.weightDenominator)
        let updatedReward ← previousReward + rewardDelta
        rewards ← liftErr (setAt rewards vi updatedReward)
    -- `flag_index != TIMELY_HEAD_FLAG_INDEX`: a plain `range` index against the checked
    -- constant, a total value comparison at the pin, so the read is the plain projection.
    else if flagIndex.val != Const.timelyHeadFlagIndex.toPlainNat then
      let previousPenalty ← liftErr (getAt penalties vi)
      let penaltyDelta ← baseReward * weight / Const.weightDenominator
      let updatedPenalty ← previousPenalty + penaltyDelta
      penalties ← liftErr (setAt penalties vi updatedPenalty)
  return (rewards, penalties)

/-- `get_inactivity_penalty_deltas` (`fulu/mainnet.py:1815-1833`): penalties only.
The numerator is the checked `effective_balance * inactivity_scores[index]`
product, the divisor the checked product
`INACTIVITY_SCORE_BIAS * INACTIVITY_PENALTY_QUOTIENT_BELLATRIX`, and the `+=` the
checked `Gwei` add. The two reads `state.validators[index]` and
`state.inactivity_scores[index]` raise `IndexError` past the end, so they go through
`getAt` in the pyspec's order. -/
forkdef getInactivityPenaltyDeltas (state : State) : Except StateTransitionError (Array Gwei) := do
  let validators := state.validators
  let iscores := state.inactivityScores
  let mut penalties := Array.replicate validators.size (0 : Gwei)
  let matchingTarget ← getUnslashedParticipatingIndices state Const.timelyTargetFlagIndex.toPlainNat (previousEpochOf state)

  for vi in ← getEligibleValidatorIndices state do
    if !matchingTarget.contains vi then
      let validator ← liftErr (getAt validators vi)
      let score ← liftErr (getAt iscores vi)
      let num ← validator.effectiveBalance * score
      -- `INACTIVITY_SCORE_BIAS` is a checked config value at the pin, so the
      -- divisor is the checked product, with no `Nat` intermediate over a checked
      -- operand (`SPEC_ARITHMETIC.md` §6). The product binds each time Python forms
      -- it, inside the loop, so an overflow raises only once a penalty is due.
      let denom ← Const.inactivityScoreBias * Const.inactivityPenaltyQuotientBellatrix
      -- `penalties[index] += …` reads the element before it forms the right side.
      let previousPenalty ← liftErr (getAt penalties vi)
      let delta ← num / denom
      let updated ← previousPenalty + delta
      penalties ← liftErr (setAt penalties vi updated)
  return penalties

/-- Apply per-validator `(rewards, penalties)` to balances. `increaseBalance` rejects on a
`uint64` overflow, so the fold runs in `StateTransition`. Each call casts the position with
the pyspec's checked `ValidatorIndex(index)` (`fulu/minimal.py:1840-1841`). The delta arrays
have the registry's length, so their reads are structural. Two obstacles keep that tie out
of the body: the producers fill the arrays through `setAt` inside a loop, so a refined
return (`Vector Gwei n`) needs a loop invariant for the length the body cannot discharge
locally, and `processRewardsAndPenalties` applies the deltas to the state after earlier
calls, so the read's bound also needs that `increaseBalance` / `decreaseBalance` keep
`validators.size` across calls. A refined producer return would reach the `runRewards`
serialization path as a consequence (Gloas and Heze build the same `Deltas` blobs from these
functions), not as the cause. The two reads keep the total form and default past an end no
reachable caller passes; the review of attempt 1 accepted this documented form (no seam
follow-up), and the reads are recorded in the provable-indexing section of `FUTURE_WORK.md`. -/
forkdef applyDeltas (rewards penalties : Array Gwei) (state : State) :
    StateTransition State := do
  let mut state := state
  for i in [0 : state.validators.size] do
    let vi ← CLUint64.ofNat? i
    state ← increaseBalance state vi (rewards[i]!)
    let vi ← CLUint64.ofNat? i
    state ← decreaseBalance state vi (penalties[i]!)
  return state

/-- `process_rewards_and_penalties`. -/
forkdef processRewardsAndPenalties : StateTransition Unit := do
  let state ← get
  if currentEpochOf state == Const.genesisEpoch then pure ()
  else
    -- `get_flag_index_deltas(state, flag_index)` for the three flag positions. `List.finRange`
    -- is `List.range 3` carried as `Fin 3`, the same positions in the same order, so the
    -- refined flag index threads to the weight read.
    let flagDeltas ← liftErr ((List.finRange 3).mapM (fun f => getFlagIndexDeltas state f))
    let inactPenalties ← liftErr (getInactivityPenaltyDeltas state)
    let zeros := Array.replicate state.validators.size (0 : Gwei)

    for (rewards, penalties) in flagDeltas do
      set (← applyDeltas rewards penalties (← get))
    set (← applyDeltas zeros inactPenalties (← get))

/-! ## Registry updates -/

/-- `process_registry_updates` (`fulu/mainnet.py:1852-1868`; Electra: activation
eligibility, ejections, and churn-unlimited activations in one pass). The pinned loop body
is one `if` / `elif` / `elif` chain, so a validator takes at most one of the three
updates. A queue-eligible validator therefore skips the ejection and activation tests,
even when it also passes them (an `EJECTION_BALANCE` at or above
`MIN_ACTIVATION_BALANCE`, or a finalized epoch at `FAR_FUTURE_EPOCH`). -/
forkdef processRegistryUpdates : StateTransition Unit := do
  let currentEpoch := currentEpochOf (← get)
  let activationEpoch ← computeActivationExitEpoch currentEpoch
  -- The registry snapshot the walk reads. The pyspec reads `state.validators[index]` fresh
  -- each iteration, but every write below goes through the enumerated position of its own
  -- iteration and only after that position's read (the queue-eligible and activation
  -- branches `modify idx`; `initiateValidatorExit` writes through `modValidator` at the
  -- same position), so the snapshot read is the value the fresh registry holds, and the
  -- loop bound is the read's proof (the `getActiveValidatorIndices` pattern).
  let validators := (← get).validators.toArray

  for h : idx in [0 : validators.size] do
    let state ← get
    let validator := validators[idx]
    -- The two field writes go through the enumerated position, as the pyspec writes
    -- through the `validator` object; only the exit call casts `ValidatorIndex(index)`.
    if isEligibleForActivationQueue validator then
      -- `validator.activation_eligibility_epoch = current_epoch + 1`: the checked `Epoch`
      -- add, formed in this branch only, as Python forms it.
      let nextEligibility ← currentEpoch + 1
      modifyState fun state =>
        { state with validators := state.validators.modify idx fun validator =>
            { validator with activationEligibilityEpoch := nextEligibility } }
    else if isActiveValidator validator currentEpoch && validator.effectiveBalance ≤ Const.ejectionBalanceG then
      let vi ← CLUint64.ofNat? idx
      initiateValidatorExit vi
    else if isEligibleForActivation state validator then
      modifyState fun state =>
        { state with validators := state.validators.modify idx fun validator =>
            { validator with activationEpoch := activationEpoch } }

/-! ## Slashings (epoch penalty) -/

/-- `process_slashings` (`fulu/mainnet.py:1871-1891`). The `sum(state.slashings)`
accumulator and the multiplier product are the checked `Gwei` chain; the
increment division divides first, the guard the spec writes out
(`SPEC_ARITHMETIC.md` §3.5). Each intermediate binds where the pyspec forms it. -/
forkdef processSlashings : StateTransition Unit := do
  let state ← get
  let epoch := currentEpochOf state
  let totalBalance ← liftErr (getTotalActiveBalance state)
  let sumSlashings ← state.slashings.toArray.foldlM (fun acc x => acc + x) (0 : Gwei)
  let scaled ← sumSlashings * Const.proportionalSlashingMultiplierBellatrix
  let adjusted := min scaled totalBalance
  let increment := Const.effectiveBalanceIncrementG
  let penaltyPerIncrement ← adjusted / (totalBalance / increment)

  -- `EPOCHS_PER_SLASHINGS_VECTOR // 2`: a checked division by the literal `2`, which
  -- never raises, so it binds once before the loop.
  let halfRing ← Const.epochsPerSlashingsVectorC / 2
  -- The registry snapshot: the loop writes only balances (`decreaseBalance`), so every
  -- position's snapshot read is the value the fresh registry holds, and the loop bound is
  -- the read's proof.
  let validators := state.validators.toArray
  let mut state := state
  for h : i in [0 : validators.size] do
    let validator := validators[i]
    -- `validator.slashed and epoch + EPOCHS_PER_SLASHINGS_VECTOR // 2 == …`: Python's `and`
    -- short-circuits, so the checked `Epoch` sum forms only for a slashed validator, and
    -- binds inside that branch (`SPEC_ARITHMETIC.md` §4.3).
    if validator.slashed then
      let withdrawableBound ← epoch + halfRing
      if withdrawableBound == validator.withdrawableEpoch then
        let increments ← validator.effectiveBalance / increment
        let penalty ← penaltyPerIncrement * increments
        -- `decrease_balance(state, ValidatorIndex(index), penalty)`: the checked cast.
        let vi ← CLUint64.ofNat? i
        state ← decreaseBalance state vi penalty
  set state

/-! ## Pending deposits (Electra deposit queue) -/

/-- `process_pending_deposits` (`fulu/mainnet.py:6098-6152`), one body in the pinned text's
shape. The scan is a `for` over the pending-deposit array: the queue is finite, so the
loop is structural and total, with no fuel or measure (`Array.forIn` recurses on the
count of entries left). Python's `break` is Lean's `break`, so each stop reads where the
spec writes it.

A deposit for a withdrawn validator applies without consuming churn. A deposit for an
exiting validator is postponed. Any other deposit applies while it fits the per-epoch
churn, and the scan stops once it does not. Only that churn stop carries
`available_for_processing - processed_amount` into `deposit_balance_to_consume`; the
not-finalized and per-epoch-limit stops, and a scan that reaches the end, reset it to
zero.

Fulu drops Electra's eth1-bridge stop, because Fulu removes the former deposit
mechanism (consensus-specs #4704, in the text since alpha.12). `next_deposit_index` is
a plain Python `int` counter that also slices the queue, so it stays a structural
`Nat`. -/
forkdef processPendingDeposits : StateTransition Unit := do
  let state ← get
  let nextEpoch ← currentEpochOf state + 1
  let availableForProcessing ←
    state.depositBalanceToConsume + (← liftErr (getActivationExitChurnLimit state))
  let mut processedAmount : Gwei := 0
  let mut nextDepositIndex := 0
  let mut depositsToPostpone : Array PendingDeposit := #[]
  let mut isChurnLimitReached := false
  let finalizedSlot ← computeStartSlotAtEpoch state.finalizedCheckpoint.epoch
  let pendingDeposits := state.pendingDeposits.toArray

  for deposit in pendingDeposits do
    -- Check if deposit has been finalized, otherwise, stop processing.
    if deposit.slot > finalizedSlot then break
    -- Check if number of processed deposits has not reached the limit, otherwise, stop
    -- processing.
    if nextDepositIndex ≥ Const.maxPendingDepositsPerEpoch then break

    -- Read validator state. `apply_pending_deposit` can add a validator, so each
    -- deposit reads the current registry. An unknown pubkey leaves both flags false.
    let state ← get
    let (isValidatorExited, isValidatorWithdrawn) :=
      match validatorIndexByPubkey? state deposit.pubkey with
      | some vi =>
        -- `vi : Fin state.validators.size` carries the registry bound from the scan.
        let validator := state.validators[vi]
        (decide (validator.exitEpoch < Const.farFutureEpoch),
          decide (validator.withdrawableEpoch < nextEpoch))
      | none => (false, false)

    if isValidatorWithdrawn then
      -- Deposited balance will never become active. Increase balance but do not consume
      -- churn.
      applyPendingDeposit deposit
    else if isValidatorExited then
      -- Validator is exiting, postpone the deposit until after withdrawable epoch.
      depositsToPostpone := depositsToPostpone.push deposit
    else
      -- Check if deposit fits in the churn, otherwise, do no more deposit processing in
      -- this epoch. The sum is the checked `Gwei` add, formed only in this branch.
      isChurnLimitReached := (← processedAmount + deposit.amount) > availableForProcessing
      if isChurnLimitReached then break
      -- Consume churn and apply deposit.
      processedAmount ← processedAmount + deposit.amount
      applyPendingDeposit deposit

    -- Regardless of how the deposit was handled, we move on in the queue.
    nextDepositIndex := nextDepositIndex + 1

  -- `pending_deposits[next_deposit_index:] + deposits_to_postpone`, then the
  -- `PENDING_DEPOSITS_LIMIT` cap, which raises `.listFull` before the churn write.
  let remaining : SSZList PendingDeposit Const.pendingDepositsLimit ←
    sszOfArrayM "pendingDeposits" (pendingDeposits.extract nextDepositIndex ++ depositsToPostpone)
  -- Accumulate churn only if the churn limit has been hit. The checked subtraction forms
  -- only in that branch, as Python's does.
  let depositBalance : Gwei ←
    if isChurnLimitReached then availableForProcessing - processedAmount else pure 0
  modifyState fun state => { state with
    pendingDeposits := remaining,
    depositBalanceToConsume := depositBalance }

/-! ## Pending consolidations -/

/-- The consolidation-queue scan. Returns the next-pending index, tail-recursive on
`fuel = #consolidations`. A slashed source is skipped; an unwithdrawable source
stops the scan; otherwise the source's effective balance moves to the target. -/
forkdef pcLoop (cons : Array PendingConsolidation) (nextEpoch : Epoch) : StateTransition Nat :=
  -- Threaded accumulator is the next-pending index `npc`; `fuelLoop` owns the counter. Fuel
  -- rather than a measure (§7.2): an unwithdrawable source stops the scan early, so `npc` is
  -- the only quantity that moves and the stop is data-dependent, not structural. Fuel is
  -- `cons.size + 1`: the `npc ≥ cons.size` guard fires as
  -- a `.done` one step before exhaustion, so the `exhausted` value is unreachable. A slashed
  -- source `.next`s; an unwithdrawable source `.done`s; a moved balance `.next`s.
  fuelLoop (cons.size + 1) (0 : Nat) (cons.size) fun npc => do
    if h : npc ≥ cons.size then return .done npc
    else
      let state ← get
      -- The guard above bounds the read.
      let pc := cons[npc]'(by omega)
      -- `pc.sourceIndex` is a data-derived validator index from the queued
      -- consolidation; the source validator and balance reads go through `sszGetIdx`,
      -- so an out-of-range source rejects with `outOfBounds` instead of masking.
      let src ← sszGetIdx state.validators pc.sourceIndex
      if src.slashed then return .next (npc + 1)
      else if src.withdrawableEpoch > nextEpoch then return .done npc
      else
        let srcBal ← sszGetIdx state.balances pc.sourceIndex
        -- `source_effective_balance = min(balances[source_index],
        -- source_validator.effective_balance)`: `min` picks an operand, total.
        let amt := min srcBal src.effectiveBalance
        let state ← decreaseBalance state pc.sourceIndex amt
        set (← increaseBalance state pc.targetIndex amt)
        return .next (npc + 1)

/-- `process_pending_consolidations`. -/
forkdef processPendingConsolidations : StateTransition Unit := do
  let state ← get
  let nextEpoch ← currentEpochOf state + 1
  let pending := state.pendingConsolidations
  let cons := pending.toArray
  let npc ← pcLoop cons nextEpoch

  modifyState fun state =>
    { state with pendingConsolidations := sszDrop pending npc }

/-! ## Effective-balance updates -/

/-- `process_effective_balance_updates` (`fulu/mainnet.py:1901-1917`), the
hysteresis rule. The thresholds are the checked `Gwei` chain
`EFFECTIVE_BALANCE_INCREMENT // HYSTERESIS_QUOTIENT` and its multiplier
products, and each comparison operand binds where the pyspec forms it; the
Python `or` short-circuits, so the upward add forms only when the downward
comparison is false. The reset is the checked round-and-cap pair. -/
forkdef processEffectiveBalanceUpdates : StateTransition Unit := do
  let mut state ← get

  -- The registry snapshot: position `i` is written only by its own iteration, after its
  -- read (`validators.modify i`), so the snapshot read is the value the fresh registry
  -- holds, and the loop bound is the read's proof.
  let validators := state.validators.toArray
  for h : i in [0 : validators.size] do
    -- `balance = state.balances[index]` comes first (`fulu/minimal.py:1896`), a raising
    -- list read: a `balances` list shorter than the registry raises `IndexError` here.
    let validator := validators[i]
    let balance ← sszGetIdx state.balances i
    -- Python assigns the three thresholds inside the loop
    -- (`fulu/mainnet.py:1903-1907`), so they form only for a validator that
    -- exists; a degenerate configuration raises there, not before the loop.
    let hysteresisIncrement ← Const.effectiveBalanceIncrementG / Const.hysteresisQuotient
    let downward ← hysteresisIncrement * Const.hysteresisDownwardMultiplier
    let upward ← hysteresisIncrement * Const.hysteresisUpwardMultiplier
    let downwardHit ← balance + downward
    let hit ← if downwardHit < validator.effectiveBalance then pure true
              else do
                let upwardHit ← validator.effectiveBalance + upward
                pure (upwardHit < balance)
    if hit then
      let rounded ← balance % Const.effectiveBalanceIncrementG
      let excess ← balance - rounded
      let newEff := min excess (getMaxEffectiveBalance validator)
      -- The pyspec writes through the enumerated `validator` object, with no cast.
      state := { state with validators := state.validators.modify i fun validator =>
        { validator with effectiveBalance := newEff } }
  set state

/-- `process_slashings_reset`: zero the next epoch's slashings slot. The index is in
range by construction (`nextEpoch % EPOCHS_PER_SLASHINGS_VECTOR`). The `set!` element
write leaves the vector unchanged out of range, so it is total and fits the `modifyState`
context with no reject path. -/
forkdef processSlashingsReset : StateTransition Unit := do
  let nextEpoch ← (← getCurrentEpoch) + 1
  -- `nextEpoch % EPOCHS_PER_SLASHINGS_VECTOR` is the checked modulo; its in-range
  -- remainder is the write index (§4.5: the projection the mod bound permits).
  let idx ← nextEpoch % Const.epochsPerSlashingsVectorC
  modifyState fun state =>
    { state with slashings := state.slashings.set! idx.toPlainNat (0 : Gwei) }

/-- `process_randao_mixes_reset`: carry the current epoch's RANDAO mix into the
next epoch's slot. -/
forkdef processRandaoMixesReset : StateTransition Unit := do
  let currentEpoch ← getCurrentEpoch
  let mix ← getRandaoMix currentEpoch
  let nextEpoch ← currentEpoch + 1
  let idx ← nextEpoch % Const.epochsPerHistoricalVectorC
  modifyState fun state =>
    { state with randaoMixes := state.randaoMixes.set! idx.toPlainNat mix }

/-- `process_eth1_data_reset`: clear the eth1 vote tally at the end of a voting
period. -/
forkdef processEth1DataReset : StateTransition Unit := do
  let nextEpoch ← (← getCurrentEpoch) + 1
  let period ← nextEpoch % Const.epochsPerEth1VotingPeriodC
  if period == (0 : Epoch) then
    modifyState fun state =>
      { state with eth1DataVotes := sszOfArray #[] (by simp) }

/-- `process_historical_summaries_update`: at the end of a historical-root period,
append a summary of the block-roots and state-roots vectors. -/
forkdef processHistoricalSummariesUpdate : StateTransition Unit := do
  let nextEpoch ← (← getCurrentEpoch) + 1
  -- `SLOTS_PER_HISTORICAL_ROOT // SLOTS_PER_EPOCH` stays the structural `Nat` quotient of
  -- the two slot-side constants; the mixed modulo keeps the checked raise (§4.2).
  let period ← (nextEpoch % (Const.slotsPerHistoricalRoot / Const.slotsPerEpoch) : Checked _)
  if period == (0 : Epoch) then
    let state ← get
    let summary : HistoricalSummary :=
      { blockSummaryRoot := htr state.blockRoots,
        stateSummaryRoot := htr state.stateRoots }
    appendState historicalSummaries summary

/-- `process_participation_flag_updates`: rotate current participation into
previous and reset current to all-zero flags, one per validator. -/
forkdef processParticipationFlagUpdates : StateTransition Unit := do
  let state ← get
  let current := state.currentEpochParticipation
  let count := state.validators.size
  let zeros : SSZList ParticipationFlags Const.validatorRegistryLimit ←
    sszOfArrayM "currentEpochParticipation" (Array.replicate count (0 : ParticipationFlags))
  modifyState fun state => { state with
    previousEpochParticipation := current,
    currentEpochParticipation  := zeros }

/-! ## Sync-committee rotation & proposer lookahead (shuffle-dependent) -/

/-- `process_sync_committee_updates`: at a sync-committee-period boundary, rotate
`next` into `current` and select a fresh `next` (balance-weighted, with the real
BLS aggregate pubkey). -/
forkdef processSyncCommitteeUpdates : StateTransition Unit := do
  let state ← get
  let nextEpoch ← currentEpochOf state + 1
  let period ← nextEpoch % Const.epochsPerSyncCommitteePeriodC
  if period == (0 : Epoch) then
    let nsc ← liftErr (getNextSyncCommittee state)
    set { state with
      currentSyncCommittee := state.nextSyncCommittee,
      nextSyncCommittee := nsc }

/-- `process_proposer_lookahead` (Fulu, EIP-7917): shift out the first epoch's
proposers and append the freshly-computed proposers for
`current_epoch + MIN_SEED_LOOKAHEAD + 1`. -/
forkdef processProposerLookahead : StateTransition Unit := do
  let state ← get
  -- `get_current_epoch(state) + MIN_SEED_LOOKAHEAD + 1`: the checked `Epoch` chain, bound
  -- before the proposer walk it feeds.
  let lookaheadEpoch ← currentEpochOf state + Const.minSeedLookahead + 1
  let newProposers ←
    liftErr (getBeaconProposerIndices state lookaheadEpoch)
  let old := state.proposerLookahead
  -- `last_epoch_start = len - SLOTS_PER_EPOCH` (`fulu/minimal.py:6621`) is
  -- `MIN_SEED_LOOKAHEAD * SLOTS_PER_EPOCH`: that many leading slots copy the window read
  -- forward by one epoch; the last `SLOTS_PER_EPOCH` slots take the fresh proposers.
  set { state with proposerLookahead :=
    (shiftWindow old Const.slotsPerEpoch (Const.minSeedLookahead.toPlainNat * Const.slotsPerEpoch)
      -- The fill's offset `k` runs below one epoch, the fresh window's length. The
      -- producer's one-per-slot length is `getBeaconProposerIndices_size`
      -- (`Proofs/Fulu/EpochProcessing.lean`), which the body cannot cite across the import
      -- cycle, and `getBeaconProposerIndices` returns an `Array` with no length in its
      -- type. So no bound source carries the read's bound here, and the read stays total,
      -- recorded in the provable-indexing section of `FUTURE_WORK.md`.
      (fun k => newProposers[k.val]!)
      -- The window holds `(MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH` slots, so the kept
      -- prefix read forward by one epoch fits: `Nat.add_mul` splits the product for `omega`.
      (by rw [Nat.add_mul]; omega)) }

end

end EthCLSpecs.Fulu
