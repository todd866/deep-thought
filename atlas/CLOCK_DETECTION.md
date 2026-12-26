# How many trials make the hidden clock detectable?

The [phase history model](PHASE_HISTORY.md) gives three signs per trial.
An observer must distinguish two equally likely cases, fixed for all N
independent trials. In the live case the known triple moment is
m = u³ (ab)^i (ac)^j with |m| ≤ 1. In the reset case the moment vanishes
and all eight outcomes are equally likely. This tests survival of memory.
Estimating an unknown interval is a separate inference problem.

For observed signs x,y,z the likelihood ratio is 1 + m xyz. Multiply
these factors and choose live when the product is at least one. This
maximises success for each possible transcript, including against randomised
rules. One parity bit per trial therefore preserves optimal performance.
Keeping just two fixed readings per trial leaves success at chance.

Under reset, the product L has mean one and second moment (1+m²)^N.
For a decision rule calling live with probability d, success S satisfies

    4S − 2 = E_reset[(L − 1)(2d − 1)].
    (4S − 2)² ≤ (1+m²)^N − 1.

The second line follows from Cauchy–Schwarz. Consequently 75% success
requires (1+m²)^N ≥ 2 and hence N m² ≥ 1/2. With ab = ac = r in (0,1)
and nonzero u, the necessary trial budget grows at least as
1/(2 u⁶ r^(2(i+j))). The bound holds even with unlimited memory.
At m = 0 no sample size helps.

| Moment | First N reaching 75% success |
|---|---:|
| 1/2 | 7 |
| 1/4 | 29 |
| 1/8 | 116 |

For m = p/q, group transcripts by the count k of positive parities.
There are four triples of each parity. Cancelling their multiplicity gives

    S_opt = sum_k binom(N,k) max((q+p)^k (q-p)^(N-k), q^N) / (2 (2q)^N).

[Lean](ClockDetection.lean) checks the likelihood link, optimal rule,
compression and bounds for rational parameters. [Exact integer tests](test_clock_detection.py)
enumerate every transcript through N = 4 and independently scan the
binomial formula for the table. Run atlas/check-clock-detection.sh and
python3 -B atlas/test_clock_detection.py from the repository root.

The experiment assumes calibrated dynamics, ordered readings and fresh
trials. It supplies no physical cost per trial or mechanism for resetting
a closed universe. A compact sufficient record can still be expensive to acquire.
