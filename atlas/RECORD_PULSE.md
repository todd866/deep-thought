# A perfect autonomous write can be a pulse

Let a finite system repeatedly apply the same permutation P. Sample the
initial state X uniformly. The target R(X) and the reader C(X) are fixed
functions. Write e(t) for the probability that C(P^t X) differs from R(X).

For 0 ≤ k ≤ d the error rates obey

    |e(d+k) − e(d−k)| ≤ 2 e(d).

If the reader is perfect at d, the entire joint table of target and
reading after the peak is the transpose of the table before the peak.
This follows by changing variables X ↦ P^k X and substituting C(P^d X) = R(X).
The approximate version uses the triangle inequality twice. The two
reader-to-reader disagreement probabilities over equal lags coincide by
stationarity. The output sequence need not itself be time reversible.

Consequently, if success is 50% at step 0, the worse of steps 1 and 2
can reach at most 5/6. This bound is sharp. On a uniform cycle of length
12 advancing by one, use these sets of states for value one.

| Observable | States |
| --- | --- |
| Target | 0, 1, 2, 5, 10, 11 |
| Reader | 0, 1, 2, 3, 4, 6 |

For each target bit separately the success counts are 3, 5, 5 out of 6.
Perfect accuracy at step 1 would force step 2 back to 3 out of 6 on
average. This optimisation concerns arbitrary observables, without a
spatial constraint. The 12-state example establishes no local optimum.

## A fixed local rule with no scheduled gates

Use a ring of N sites with two residues per site. At every site j retain
a pad b_j and send a_j − b_j one site clockwise as the next mobile value.
The inverse recovers a_j from the new mobile at j+1 plus b_j. All sites
use the same rule. For 0 < d < N use the fixed readout

    C_d = a_d + b_0 + … + b_(d−1).

One update sends C_d to the former C_(d−1). Thus after d updates C_d
equals the original a_0 for every input. Conditional on any chosen a_0,
sample all other entries independently uniformly modulo n. At t < d the
readout includes an independent uniform mobile a_(d−t). It has exactly
1/n chance to match. The transpose identity gives the same conditional
law for d < t ≤ 2d. This also holds for biased target preparations by
conditioning. There is no assertion about all later recurrences.

The [scheduled sweep](RECORD_SWEEP.md) and this construction use different
state spaces. Here the relation involves d pads and one mobile, and the
ring allows the signal to continue. The observation path need not be the
shortest path around the ring. The collective readout itself is supplied.
No claim about the cost of collecting it locally follows.

## What persistence would require

The moving relation is still recoverable at the next site. Its loss at a
fixed reader is distinct from erasure. Under uniform starts an autonomous
permutation cannot give the same fixed reader both a perfect sudden onset
and a perfect plateau. A prepared blank memory can change the initial
ensemble. Tracking a moving reader changes the observable. Neither is
covered by the general bound without further analysis. The fixed update
removes the external gate schedule while retaining discrete iteration.

[Lean](RecordPulse.lean) verifies the mirror inequality, transpose identity,
two-reading optimum and ring counts. Run `atlas/check-record-pulse.sh` and
`python3 -B -m unittest atlas/test_record_pulse.py`.
