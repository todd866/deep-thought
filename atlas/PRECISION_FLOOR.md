# A precision lower bound for any decoder

Fix a window [0,T], T > 0, and a speed cap B > 2. All angles start
at zero and mean squared speed is 4. Put R = min(exp(−2T), 2(B−2)).
For every integer m ≥ 3 there are two populations of **m members each**
whose speed laws are at least R/m apart in W₂ but whose gain traces
differ uniformly by at most 2^(1−m) cosh(√3 T).

With deterministic pointwise error ε ≥ 2^(−m) cosh(√3 T), the midpoint
trace is possible for both populations. Every decoder of that record
has worst-case W₂ error at least R/(2m), even with size reported and
continuous observation. This includes adaptive sampling of that record.
Taking m = max(3, ceil(log₂(cosh(√3 T)/ε))) rules out any uniform
positive power of ε as a recovery rate at fixed T across population sizes.
This is compatible with [finite approximate recovery](BOUNDED_READOUT.md).
It does not show that the existing algorithm achieves the optimal rate.

For T = 1, B = 2.5 and m = 20, a gain error allowance of 0.000003
already admits a common record, forcing at least 0.00338 worst-case
W₂ error. The lower bound is conservative.

## Two rotated polygons

Take the 2m angles jπ/m around the circle and split even from odd j.
Use speeds c + (R/2)cos(jπ/m), with c = √(4−R²/8). Each group is
uniform, positive and within the cap. A frequency l has average zero
on each m-gon unless m divides l, by summing a geometric series.
Thus polynomials in speed of degree below m have identical means,
since powers of cosine use only frequencies up to their degree.
Both groups have mean squared speed c²+R²/8 = 4.

Fold the angles onto [0,π]. Each endpoint occurs once, each interior
point twice. Pairing the sorted lists pairs each successive interval
once, so absolute gaps telescope to R. Sorted pairing minimises squared
cost since uncrossing decreases it (equal masses, or split ties).
Equivalently the cross moment is bounded by integrating the smaller
of the two marginal tail probabilities over all pairs of thresholds,
and sorted pairing attains that bound. RMS gap is at least R/m.
In fact the squared gaps sum to m R²(1−cos(π/m))/4 by the sine
difference formula. Only the lower bound is needed.

## A uniform polynomial approximation for a prescribed gain

Hold any continuous forcing C in [0,2] fixed. Let a₀ solve a″ = −C sin a
with initial angle zero and speed c. For initial speed c+h write the
angle change as d. Iterate from d₀ = 0 by

    d_{j+1}(t,h) = ht − ∫₀ᵗ (t−s) C(s) [sin(a₀(s)+d_j(s,h))−sin a₀(s)] ds.

For a power series in h take the sum of absolute coefficients weighted
by R^degree. Products have norm at most the product of norms by convolution.
If d has zero constant term and norm D, the sine difference has norm
at most exp(D)−1 by expanding at the real a₀. The same holds for cosine.
These absolute bounds justify integration coefficient by coefficient.

Every iterate has norm at most H(t) = R sinh(2t)/2 ≤ 1/4. Indeed for
0 ≤ D ≤ 1, exp(D)−1 ≤ 2D by convexity, and H solves
H(t) = Rt + 4∫₀ᵗ (t−s)H(s) ds. Thus the nonconstant part of the
cosine readout has norm at most exp(1/4)−1 < 1. On |h| ≤ R/2 its
tail from degree m onward is bounded by 2^(−m). Lower degrees cancel
between the polygons, leaving an average gap at most 2^(1−m).
Pass this inequality to the real solution. Successive iterate differences
are bounded by R 2^j t^(2j+1)/(2j+1)! by the real sine Lipschitz bound,
so the iteration converges uniformly. No analytic continuation of the
limiting solution is required.

## Restore the feedback

Write C₁,C₂ for the actual gains. Evolve the second population also
under C₁. Its mean cosine then differs from the first by at most
A = 2^(1−m) by the prescribed-gain argument. Let D(t) be its mean
absolute angle difference from its own true trajectory under C₂.
Then |C₁−C₂| ≤ A+D, and the mean absolute acceleration difference
is at most 2D+|C₁−C₂| ≤ A+3D.

Twice integrating with zero initial differences gives
D(t) ≤ ∫₀ᵗ (t−s)(A+3D(s)) ds. Iteration bounds A+D(t) by
A cosh(√3 t), since the remainder after j iterations is bounded by
sup(A+D) 3^j T^(2j)/(2j)!, tending to zero. The cap constrains launch
speeds alone. The comparison uses real angles throughout.

## Verification boundary and a second construction

[PrecisionFloor.lean](PrecisionFloor.lean) verifies midpoint ambiguity,
the two-error inequality and polynomial cancellation for an alternative
grid. The operator alt applies m successive half differences. Its expansion
weights the m+1 equally spaced points by alternating binomial coefficients
divided by 2^m. On the interval of width R use spacing R/m and center
√(4−R²/(4m)). Each parity population has 2^(m−1) members including
multiplicities, mean squared speed 4 by the binomial variance, and every
cross gap is at least R/m. The same trace bound follows.

The rotated-polygon reduction to m members, the analytic estimates and
the decision-theoretic conclusion are paper proofs. The [tests](test_precision_floor.py)
check exact Fourier coefficients and numerically check transport and
energy for m from 3 to 80. They do not certify the dynamics.
