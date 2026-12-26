# A reversible reader cannot make its blank errors arbitrarily sparse

Keep the [stationary source and finite reversible reader](BLANK_RECURRENCE.md). Let A denote the source states where the blank answer is wrong, p their probability, and K the number of memory states. Start the reader blank. Count only errors when the memory is blank again, including the initial error. Let C(n) count those errors in the first n observations.

For every q ≥ 0,

    Pr(start in A and some n ≥ 1 has C(n)/n < q) ≤ Kq.

This holds simultaneously over every possible stopping time, even with hindsight. For p > 0 and 0 < δ < 1, at least a fraction 1−δ of initially wrong runs have error fraction at least δp/K on **every prefix**. In particular almost every initially wrong run has a strictly positive lower error density. Dropping any finite warm-up leaves that asymptotic conclusion intact. There is no single positive rate promised for every run.

For example, with K = 5 and p = 1/4, at least 90% of initially wrong runs have at least one matching error per 200 observations on average from the start. This allows long gaps.

## Why counting works

On the joint source and memory state define a mark to be 1 at a blank error and 0 elsewhere. Let V be the largest excess of q times length over marks among prefixes of length at most H, including the empty prefix. At a marked start with a sparse prefix, V is positive. Removing the first observation bounds V by q minus one plus V at the next state. At every other state the same inequality holds with the one omitted.

Sum over all memory states. The update permutes those states, so the next potentials still sum over all states. Stationarity cancels the two expected sums, leaving Kq to cover the probability of the marked starts with a sparse prefix. Let H increase. This is the maximal ergodic inequality applied to this reader, with a direct finite-horizon proof.

## Sharpness and scope

In the [uniform dial example](BLANK_RECURRENCE.md), one position out of L is marked and the memory advances modulo K only there. From that position the minimum prefix density is exactly 1/(LK). Just above that threshold the event has probability 1/L, approaching Kq. Thus the coefficient cannot be improved. An independent irrational rotation again removes every periodic source trajectory.

The source has a stationary probability law and evolves independently of memory. The permutation may depend on the source. Lean assumes measurable finite-horizon events and integrable sums of potentials, as obtained for measurable sensors and updates since the finite-horizon potentials are bounded. The result does not apply directly to a reader that overwrites its memory or to a specially prepared nonstationary start.

[Lean](BlankDensity.lean) · [Axiom audit](check-blank-density.sh) · [Tests](test_blank_density.py) enumerate all thresholds using exact fractions for cycles of lengths one through four and up to three memory states.
