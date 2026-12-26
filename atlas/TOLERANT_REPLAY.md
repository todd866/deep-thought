# How many errors can finite memory avoid?

Use the [dyadic clock](DYADIC_REPLAY.md) from step zero. A machine with
M states advances autonomously and emits a triple at each step. Count one
error whenever any component differs. Let E(N) count errors on the first
N triples. Clock parity alone is reproduced exactly with two states.

For a positive power of two a and N = 4a+1, the full record obeys

    E(4a+1) − E(a+1) ≥ min(a, max(0, 2a+1−M))
    3 E(N) + 2 M ≥ N−1.

In particular, along these observation lengths the lower limit of the
error fraction is at least one third for any fixed finite machine.
The bound also applies when a new machine of the same size is fitted
to each prefix after seeing the whole record.

## Why mistakes cannot all be moved to a few bad readings

The first bit of the target is constant on steps a+1 through 2a and
takes the opposite value from 2a+1 through 4a. By time M the simulator
is on a cycle with period d at most M. If M ≤ 2a, take the first
multiple D of d at least a. It is at most 2a. Pair each step t in the
first run with t ≥ M to t+D in the second. Predictions agree, targets
differ, and no two pairs overlap. Counting one error per pair gives the
first inequality. If M > 2a the bound on new errors is zero.

The second inequality adds disjoint contributions at successive scales.
When M ≤ a, use the bound for the shorter prefix a+1 and add a mistakes.
When M > a, the current pair count and the memory term alone suffice.
The two smallest scales follow directly since M ≥ 1.

## Corrupted observations

If a sensor corrupts at most r triples and the fitted machine disagrees
with its record at most s times, E(N) ≤ r+s by the union bound on sets.
When r+s < a the machine therefore needs at least 2a+1−r−s states.
For N = 513, r = s = 25 this gives 207. The locations can be adversarial.
The theorem assumes aligned samples. Insertions and dropped steps would
require a different error model.

## Sharp asymptotic fraction

A four-state cycle can track the second register and clock exactly,
guessing that the first register is always one. At P = 2^j, j odd,
the number of misses through step P is 2 + 2 + 8 + … + 2^(j−2)
for j ≥ 3, or (P+4)/3. This is the sum of lengths of the zero runs,
including steps zero and one. Thus the one-third lower limit is attained
on a subsequence. On even exponents this same guess misses (2P+4)/3.
There is no claim of uniform one-third accuracy loss at every endpoint.

[Lean](TolerantReplay.lean) verifies the two inequalities and sensor bound.
The four-state construction and limit argument are given above.
[Tests](test_tolerant_replay.py) enumerate all updates through four states,
check optimal cycle predictions at dyadic endpoints and verify both
four-state error formulas through exponent 14. Run
atlas/check-tolerant-replay.sh and python3 -B atlas/test_tolerant_replay.py.
