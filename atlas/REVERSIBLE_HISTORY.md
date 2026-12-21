# What survives a reversible control loop?

## A tracer test

On an ideal affine patch use three calibrated pulses. X(a) moves x by
a y, Y(b) moves y by b z and Z(c) translates z by c. Here a,b are
integrated shear strains and c is a length. Each pulse is volume
preserving and reversed by negating its amount. Apply in time order

    Z(c), X(a), Y(b), X(−a), Y(−b), Z(−c), Y(b), X(a), Y(−b), X(−a).

The X,Y loop subtracts ab z from x. Its inverse later adds ab z at a
different height. For every starting point the final displacement is
(−abc,0,0). All first and ordered second integrals of the piecewise
linear control path vanish, including those of arbitrary linear
projections. A predictor using only these integrals cannot reproduce
both this response and the null. This statement excludes neither
timing-sensitive pair statistics nor general nonlinear estimators.

For a = b = 0.2 and c = 100 micrometres the predicted x shift is −4
micrometres. Halving all three gives −0.5 micrometres. Reverse the sign
of c to reverse the displacement. Omit any one pulse family to get
zero. An exact time-reversed sequence after the original returns every
point. These are analytical predictions, not measurements.

First calibrate each single pulse on an independent tracer grid.
Check the affine approximation throughout the visited volume. Use
matched durations and zero-amplitude placeholders for omission controls.
Test several amplitude scales, both signs, and the full inverse. Report
the residual relative to the composed calibrated maps, with uncertainties
from boundary effects, diffusion, drift, inertia and tracking. A residual
consistent with zero supports this ordinary kinematic explanation.
No claim of anomalous physics follows from a nonzero shift alone.
In a real apparatus the Z translation must be relative to the shear
profile. Moving the profile and sample together changes the experiment.

This is geometric memory. The complete inverse retraces the state.
Rate-independent hysteresis, stable switching thresholds, heat loss
and autonomous computation require separate evidence. Relevant prior
art includes [geometric mixing](https://pmc.ncbi.nlm.nih.gov/articles/PMC7422868/)
and [Lie bracket steering](https://people.eecs.berkeley.edu/~sastry/pubs/Pdfs.1998%26Before/MurrayNonholonomic1993.pdf).
The exact affine example is a benchmark. A priority claim would require
a wider search. Run atlas/check-shear-history.sh for seven Lean results.

## When is the collective bit forced?

[ParityCurrent](PARITY_CURRENT.md) starts from a parity encoding. In
ParityRigidity take D(w) to be the difference between two laws on the
same binary words. If every one-coordinate deletion agrees, D changes
sign along each cube edge. Thus it is exactly a constant times parity.
If each marginal cell discrepancy is at most ε, the parity-corrected
D varies by at most nε. If any cell has absolute gap greater than nε,
the only binary code that never puts opposite likelihood preferences
in one bin is parity up to exchanging its two labels. This is a
worst-case per-cell criterion. It does not make parity sufficient for
the full likelihood ratio for arbitrary laws.

The Euler detector in [FlowExchange](FLOW_EXCHANGE.md) has a difference
of r t u / 16 between b = +1 and −1 for each sign triple (r,t,u).
Hence the criterion applies with n=3 and ε=0. The bridge here is a
paper substitution of the two verified formulas. It does not identify
the Euler work term with thermodynamic dissipation.

## What a faulty observer can infer

[HiddenCurrent](HIDDEN_CURRENT.md) admits a sharp ambiguity. For every
positive baseline drive u, all finite histories of state and route under
a perfect detector can also arise in law at arbitrarily high production
with a symmetric route error below 1−share(u). The two models use
different error rates. On visible changes write q for the probability
that the route agrees with the departing state.

Two detectors reading the same true route with independent symmetric
errors below 1/2 identify the drive. If A and B are their mean signed
agreements with the departing state and C their mean signed agreement
with each other, AB/C = (2q−1)². The sign of A resolves the ambiguity.
These are population quantities. Shared errors defeat that inference.
For independent bit errors e across n labels per detector C=(1−2e)^(2n).
The relative variance per trial of the agreement sign is (1−2e)^(−4n)−1.
At e=1% and n=100, estimating C alone to 10% relative standard error
by the sample mean requires 323174 independent events. Local comparisons
before compression can estimate each factor. Uncertainty in the product
must still be propagated. Run atlas/check-route-calibration.sh and
atlas/check-parity-rigidity.sh for twelve and three Lean results.

## Publication boundary

[Lynn et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC9751844/) already
give an XOR example of purely triplet irreversibility. [Luppi et al.](https://arxiv.org/abs/2308.05664)
study high-order temporal irreversibility. [Nguyen](https://arxiv.org/abs/2611.13110)
studies hidden microscopic irreversibility in a quantum counter model.
Our finite route model has finite production at each finite bias.
The unboundedness is across the family. Exact parity rigidity follows
from elementary cube geometry. Treat the combined formalisation,
identifiability limits and controls as a candidate methods contribution.
No new law of turbulence, equivalence of the models or priority for the
individual arguments has been established.
