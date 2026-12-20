# A hidden distinction can outlast any finite observation window

Two preparations give the same entire weak-link trace. A single common
interaction can still turn the distinction into a durable winding record.
With a positive disturbance budget the guaranteed time to read is finite,
even though a timely read can persist indefinitely.

## Protocol

Use the [three-link ring](SLIP_SCHEDULE.md) with coordinates (z,x,y)
in turns. Prepare cleanly from equal thirds by a left or right update at
r = 9/14. The resulting states are (9,5,7)/21 and (9,7,5)/21. Only z
is observed. Apply n parallel updates at r = 3/5. Probe both with a right
update at r = 7/10, wrap above half a turn, then maintain at r = 3/5.
After every move except preparation allow a zero-sum additive perturbation
whose components have magnitude at most ε. Read success requires strict
separation at the probe and permanent retention under parallel maintenance.

## What is hidden

With the same kicks in both histories the z readings coincide at every
delay prefix. The x difference is exactly (2/21)(7/10)^n and the y
difference is its negative. This follows because the parallel z update
uses only z and the total sum, while a side imbalance contracts by 7/10.
The probe instead responds to 1−x. It converts the hidden difference
into a winding change on the left path only.

## Exact deadline

Write a = (7/10)^n. The smallest guaranteed distance on the correct side
of the probe threshold is a/30 − ε(10−7a)/3. The accumulated side error
is bounded by ε(1−a)/(1−7/10), and the probe adds its own disturbance.
Repeated kicks (0,ε,−ε) and a final (−ε,ε,0) attain the adverse bound for
the left path. Thus the exact criterion is

    ε < a/(100−70a).

For ε = 1/200 the read is guaranteed after zero, one or two waits. On
the third wait the specified adverse sequence can prevent the slip.
With ε = 0 any finite wait works. At any positive budget the guarantee
eventually expires. This is worst-case reliability, not a prediction of
random lifetimes or disappearance of the underlying distinction.

## Scaling and limits

For N independent rings, all 2^N preparation words give the same vector
of z histories under matched kicks. A common probe rule recovers each
bit at its own site if the deadline is met. This uses N rings and N
local readouts. No coupling between rings, infinite physical storage,
or biological mechanism is inferred. The formal product is indexed by
an arbitrary type and gives a pointwise result.

[Lean](SlipSchedule.lean) proves `invisible`, `sharpDelay`, `finiteHorizon`,
`hiddenWord` and `readWord`. [Exact fraction tests](test_slip_delay.py)
check extremal sequences and ties. Run `sh atlas/check-slip-schedule.sh`
and `sh atlas/check-tests.sh -p '*slip*.py'`.

## When even the full final state is ambiguous

The probe deadline has a second meaning. Give a decoder the entire
history of z and all three final coordinates. Keep the kicks hidden.
For n ≥ 0, `probeOrWait` proves an exact equivalence.

- After n waits, the specified noisy right probe is guaranteed to
  register the bit and preserve the record.
- After n+1 waits, some decoder of the history and final state is
  guaranteed to identify the bit.

These two guarantees hold for exactly the same budgets. Each path uses
n+1 updates including the probe where applicable. This comparison does
not optimise over alternative interventions.

For N ≥ 1 passive updates put a = (7/10)^N. The sharp condition for
recovery is ε < a / (70(1−a)). Below it, checking whether x exceeds 2/7
suffices. At equality, let t = a / (70(1−a)). Apply (0,t,−t) at every
step to the left preparation and (0,−t,t) to the right. Both histories
stay strictly inside the branch. Every z reading is 3/7, and the two
final states coincide exactly at (3/7,2/7,2/7). Any larger budget
admits the same example. For ε = 1/200 the first such collision is
possible at four waits. After three waits x still identifies the bit,
although a noisy probe at that point can fail.

`fullStateThreshold` quantifies over all deterministic decoders of those
data. `wordErasure` constructs the same evidence for every word on an
arbitrary product of independent rings by choosing the hidden kicks
site by site. These are worst-case ambiguities with **different**
disturbance histories. Identical kicks cannot merge the two states in
finitely many steps (`matchedDistinct`).

## What the environment record changes

For a known kick d, subtract d from the output to obtain b. Recover the
input with m = sum(b), z = (10/3)b.z − m and x−y = (10/7)(b.x−b.y).
The remaining equation is x+y = m−z. Theorems `undoStep` and `redoStep`
verify both inverse identities. `loggedRecovery` reconstructs any initial
state from the exact final state and the ordered kicks by undoing them
in reverse order. This uses the unwrapped parallel map. It assumes exact
real arithmetic and gives no thermodynamic reversibility or numerical
stability guarantee. The full kick log is sufficient, with no claim of
minimality.

[Exact checks](test_slip_erasure.py) reproduce the collision and probe
tie, including the difference between equal and opposite kicks.
