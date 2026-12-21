# A six-site correlation survives a failed fidelity test

Reanalysis of SPINE_TIDAL_WINDOW.md at revision 20c86e4b3 of the physics
dossier. Use precisely its stationary reduction, flag on sites 4 and 8
(+1,−1), target, γ=1, δ=36×10⁻¹², r=1/2 and s=1/400. The parameter
x=2−2cos θ is dimensionless. This calculation concerns the conditional
six-qubit state in the supplied model. There are no experimental data.

| x | Cat fidelity | Pair margin | Genuine six-site entanglement certified |
|---|---:|---:|---|
| 0.000200 | 0.34208 | −0.12843 | inconclusive |
| 0.000100 | 0.50989 | +0.08661 | both |
| 0.000050 | 0.48175 | +0.07746 | pair criterion only |
| 0.000025 | 0.35948 | −0.05118 | inconclusive |

## Why the answer changes

Use the matrix-element argument of [Gühne and Seevinck](https://arxiv.org/abs/0905.1349),
in particular the GHZ criterion in Observation 5(i), extended here to six
sites. Relabel the complementary target words locally as 000000 and 111111.
Write c for the magnitude of their coherence, p for the diagonal of the
normalised conditional state, and sum once over each of the other 31
complementary pairs. Define

    G = c − Σ sqrt(p_i p_complement(i)).

A pure state product across a nontrivial cut has c equal to the geometric
mean for the one pair obtained by swapping that cut between the target
words. This follows by multiplying the four local amplitudes in either
order. For a mixture, group product terms by cut, use the triangle inequality
on coherences and Cauchy–Schwarz within each group, then enlarge the two
group populations to the full populations. Every biseparable state therefore
has G ≤ 0, even for mixtures over different cuts. A positive G suffices.

Here the target coherence is negative real. The cat fidelity margin F−1/2
subtracts the arithmetic mean for each pair instead. Hence

    G − (F−1/2) = (1/2) Σ (sqrt(p_i) − sqrt(p_complement(i)))².

A competitor with very little population at its complement depresses fidelity
more than it reduces the pair margin. At x=0.00005 this correction is about
0.09571. Retaining the pairing resolves an ambiguity in the aggregate.
Continuity gives at least two crossings of G between the tested endpoints.
No claim follows about a unique optimum or an actual separability transition.

## A linear witness using just one competing pair

We can keep the fidelity measurement and distinguish only two additional
populations. In the eight-slot ordering (+ first, − second, zero-based
indices) choose a = p₁₀₅ for (+,−,−,+,−,+,+,−) and b = p₁₃₅ for
(−,+,+,+,+,−,−,−). Both are conditional on the same flag. The first
is the long competitor endpoint. Their six unflagged signs are opposite.
I chose this pair after examining the model populations.

For this pair use sqrt(ab) ≤ a/4 + b, from (sqrt(a)−2sqrt(b))² ≥ 0.
For all other pairs use the ordinary arithmetic mean. Every biseparable
state therefore obeys

    W = F + a/4 − b/2 ≤ 1/2.

W is a linear witness score, not a new fidelity. At x=0.00005 the integer
bounds give 0.53847 < W < 0.53848. At x=0.0001 the interval is
(0.55927, 0.55928). At x=0.0002 and 0.000025 the scores are below 0.404.
The same coefficients are used at every point. The correction can weaken
a test when a is small relative to b. For noisy data use lower bounds for
F and a and an upper bound for b with joint statistical coverage. No
experimental precision or measurement settings are assumed.

[Lean](PairCorrection.lean) verifies the scalar implication from the
biseparable bound with one geometric mean. The product-state and mixture
argument above supplies that premise. Run atlas/check-pair-correction.sh.

## Reproduction and limits

Run python3 -B atlas/check_pair_witness.py with assertions enabled.
The checker independently builds distances by the integer cosine recurrence
at x=1/q. It floors off-diagonal weights to multiples of 10⁻¹², proposes a
solution by scaled integer iteration and bounds its residual against the
unrounded system. Each of 255 omitted weight fractions contributes at most
2×10⁻¹² to the row residual. At a coordinate of maximum absolute error,
the diagonal minus the sum of off-diagonal magnitudes is at least one.
Thus the residual bounds the solution error in maximum norm, regardless of
convergence of the candidate iteration. Positive populations and coherence
are enclosed before normalisation. Integer square roots round each pair
outwards. Tests compare rational endpoints before decimal presentation.

This is an arithmetic certificate conditional on the reservoir equations
and the six-qubit interpretation. The quantum premise is derived on paper. It
is independent of the classical shared-offset Lean results. Nothing here
derives the reservoir geometry, persistence of a code or an autonomous
mechanism for reusing the correlation.
