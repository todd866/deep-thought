# Time versus number of observations

Suppose the source is either the [dyadic record](DYADIC_RECORD.md)
starting at index one or an autonomous reversible finite-state machine
with at most S states and exact long-run rate 1/3. It runs continuously
between exact observations at chosen positive integer indices. We know
the start and can count unobserved steps. We test these alternatives
without reconstructing the machine.

For S = 3·2^k the earliest possible deadline is 5S/3, even with adaptive
observations. At that deadline the least number of observations has
order √S. Two observations suffice if the deadline is removed. The cost
of scheduling and waiting is external to the count of binary readings.

## A sparse schedule

Every eligible period p ≤ S is divisible by three. It suffices to
include two opposite target bits separated by p, since the simulator
must give equal outputs. Factor p = q(12t+r) with q its largest power
of two and r = 3 or 9.

For each dyadic q ≤ S/3 let N = floor(S/q) and K = max(1,floor(√(N/6))).
Read the following indices, merging duplicates.

* q(12i+2) for 0 ≤ i < K.
* q(12Kj+c) for j ≥ 0 and c = 5 or 11, keeping indices ≤ q(N+12K−10).

Choose i congruent to −t modulo K. Adding p to the first index gives
the second with j = (t+i)/K and c = r+2. Before scaling by q the first
index is twice an odd number, the second odd. Scaling by q preserves
the opposite bits. [Lean](PhaseEcho.lean) checks these identities in
`scaledConflict` and `gridWitness`.

The first offset is at most 12K−10 ≤ 2N/3. For K=1 use N ≥ 3.
Otherwise 2N/3 ≥ 4K² ≥ 12K−10. Thus every index is ≤ 5S/3.
The cost at scale q is O(K+N/K) = O(√(S/q)), a geometric sum across
powers of two. For S = 3·2^k the [matching cycle](DYADIC_CYCLE.md)
survives every observation before 5S/3, proving deadline optimality.

## Lower bound including adaptive decisions

Follow a deterministic decision procedure along the target's answer
path. Suppose it reads fewer than S/6 bits. Consider all multiples
p of three in (5S/9,S]. If no probed zero and one coincide modulo p,
a p-cycle can reproduce all the answers. Assign the constrained residues
and fill the rest to exactly p/3 ones. Both symbol budgets exceed S/6.
This machine would also cause the same adaptive choices.

Thus every such p needs an opposite pair whose positive separation is
a multiple of p. Before or at 5S/3 only p and 2p are possible. The
two ranges are disjoint, so a pair covers at most one candidate.
With h readings there are at most h²/4 opposite pairs. Consequently

    h ≥ min(S/6, 2√(floor(S/3) − floor(5S/27))).

This is a bound for exact identification under the stated promise.
A test allowing some probability of failure may use fewer observations.

## Removing the deadline

Let L be the least common multiple of all eligible periods. Read indices
L and 2L. Every candidate cycle agrees with itself there while doubling
flips the target bit. Lean checks the obstruction for any period dividing
L in `commonShift`. One reading cannot suffice since either symbol is
possible at any chosen index on a suitable three-state cycle.

For S ≥ 12 even an adaptive two-reading test needs separation at least
L. For each eligible p ≥ 6, any two residues can be filled consistently
with the target and its symbol quotas unless opposite bits collide.
So every such p must divide the separation, and 6 already covers 3.
This lower bound addresses separation, without claiming that 2L is
the earliest final index.

## Reproducible checks

| States S | Deadline | Lower bound on reads | Scheduled reads |
|---:|---:|---:|---:|
| 192 | 320 | 11 | 44 |
| 3,072 | 5,120 | 43 | 169 |
| 393,216 | 655,360 | 483 | 1,779 |

[Tests](test_dyadic_probes.py) check both queried positions and the
bit conflict for every eligible period in these examples. The
[scheduler](dyadic_probes.py) constructs the union without enumerating
all periods. The counting lower bounds, complexity and deadline
calculation are analytical. The sparse schedule assumes an exact index
reference and noiseless readings, so it supplies no autonomous clock.

[Finite sampling clocks](DYADIC_MASK.md) bound how the state budget
of a repeating sampler affects the required number of readings.
