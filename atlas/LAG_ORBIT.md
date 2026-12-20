# A line and a circle can cast the same record

Take a population with one known angular frequency ω and real coefficient vectors X and V of any finite length. Its signed configuration at phase θ is

    X cos θ + V sin θ.

At each sampled phase, observe the entire threshold curve S(t) = Σ max(|xᵢ|−t, 0) for t from zero to a bound covering the magnitudes. Its area is half the squared length of that configuration. This requires no component labels across samples. A single area is an integrated measurement, potentially requiring many individual thresholds.

## An exact blind spot

Compare X=(1,1), V=(1,1) against X=(1,1), V=(1,−1). The first trajectory retraces a line segment. The second traces a circle of radius √2. At every phase that is an integer multiple of π/2, both show magnitudes (1,1). Even the full threshold curves agree. Sampling longer on that schedule cannot distinguish the trajectories.

## Recovering geometry

Use phases −θ, 0, θ with c = cos θ and s = sin θ both nonzero. Write A, B, D for the corresponding threshold areas. The three entries of the Gram matrix of X and V follow by expanding the squares.

    Q = X·X = 2B
    P = V·V = (A+D−2c²B)/s²
    H = X·V = (D−A)/(2cs)
    G = QP−H²

The determinant G equals the sum of squared pairwise minors. It vanishes exactly when all coefficient pairs are collinear through the origin. The zero trajectory is included. For positive G the map from the two phase coordinates to the full signed configuration is injective. Restricting this linear map to the unit circle gives an ellipse with no self-intersection. Its enclosed area in its plane is π√G. In the example G is 0 versus 4.

At phase zero the squared speed is ω²P. For θ = π/4 the formula simplifies to P = 2(A+D−B). A symmetric difference alone would miss the contribution of the oscillator's acceleration. At a quarter-period P remains observable but H drops out.

The three areas identify the Gram matrix, leaving ambient orientation, individual labels and general hidden dynamics undetermined. Measuring the full signed state and measuring aggregate thresholds are distinct operations. A shared frequency, known phases and exact areas are premises. Noise is amplified near zeros of s or c.

[Lean](LagOrbit.lean) checks the integral identity, projection formula, inversion, determinant criterion, injectivity of the signed linear map and the blind pair for cs = 0. The harmonic interpretation, ellipse area and speed follow on paper. [Rational tests](test_lag_orbit.py) integrate curves using exact breakpoints for 729 three-component states and check the blind pair.

Run `sh atlas/check-lag-orbit.sh` and `python3 -B -m unittest atlas.test_lag_orbit atlas.test_lag_spectrum`.
