# Which unequal advances can be hidden?

Use the [two noisy phase observations](ECHO_NOISE.md) with uniform initial
X independent of the controls. For a finite vector d of angular residuals put

    r = ‖d‖₂,      α = max_j |d_j| / r,      σ = r.

Consider a sequence with r positive and tending to zero. In each experiment
we may choose a smooth positive initial density whose every triple of
control phases is independent uniform. The observer knows the law and
the advance, and tests replay against motion with equal prior odds.

**The optimal observer's advantage can be made to tend to zero exactly
when α tends to zero.** The preparation may depend on d. The conclusion
does not assert that one fixed law hides all advances. The restriction
to σ = r keeps the independent-control benchmark bounded away from zero.

## A diffuse vector

Use the [affine construction](ECHO_TRIPLES.md) with q = 2^k and K = q³.
Replace negative advances by positive magnitudes. At the end reflect
the corresponding initial phases by z ↦ π−z. This preserves the desired
marginals and gives the same increment since A(π−z) = A(z).

Sort magnitudes decreasingly and pad with zeros to a multiple of K.
Partition into consecutive blocks of K. Within each block use every
binary input v of length 3k once. Use **one shared** random binary
matrix H and independent uniform offsets b_l across blocks. Draw phases
in bins Hv+b_l with independent within-bin jitter and smooth them by
independent wrapped Gaussians of standard deviation 1/q.

Every triple remains independent uniform. For a pair in one block and
a singleton elsewhere, the first two labels are independent by the
affine argument. The fresh offset masks the third even given H and the
first block. Three distinct blocks have independent offsets. Discard
the padding coordinates. The shared H makes the probability of a rank
failure at most 1/q² regardless of the number of blocks.

Write D = D₀ + R, replacing each magnitude by its block minimum in D₀.
On full rank G, the smoothed variance bound summed over the conditionally
independent blocks gives

    E[D₀² 1_G] ≤ C r²/q²,      C = (49/4)(π²/3+1).

For the mismatch R use unconditional pair independence. Each correction
is centred, with magnitude at most √3 times the change of advance.
For block maxima h_l and minima a_l,

    E R² ≤ 3K Σ_l (h_l−a_l)² ≤ 3K (max_j |d_j|)².

Indeed (h_l−a_l)² ≤ h_l²−h_{l+1}² since h_l ≥ a_l ≥ h_{l+1} ≥ 0.
This argument accommodates arbitrarily many scales in the same vector.

Given G, every individual phase remains uniform by the offsets, so D is
centred. Apply the Gaussian bound conditional on G and charge at most
1/2 on its complement. Using D² ≤ 2D₀²+2R², the overall advantage is at most

    (1/2+C/4)/q² + (3/4) q³ α².

For small α choose a power of two in [α^(−2/5), 2α^(−2/5)).
This gives O(α^(4/5)). The exponent is an upper bound, with no optimality
claim. For equal advances the earlier construction gives a sharper rate.

## A dominant coordinate

Pair independence alone gives E[D | z_j] = u_j where
u_j = A(z_j+d_j)−A(z_j), hence E|D| ≥ 0.66 α r by the single-coordinate
integral for r ≤ 1/16. Also E D² ≤ 3r². For a ≥ 0 and real x,

    a|x| ≤ a² + (1−cos x) + ax².

On |x| ≤ 1 use 1−cos x ≥ x²/4 and complete the square. Outside use
|x| ≤ x². If r ≤ α/18 take B = floor(α/(18r)) and t = B r α.
Apply this inequality with x = BD and a = t/6. Since 3B²r² ≤ t/6,

    E[1−cos(BD)] ≥ (0.66/6 − 2/36)t² ≥ t²/20.

The first term of the binary sensor series now gives advantage at least
2 exp(−1/324) α⁴/(20·36²·π²), since Br ≥ α/36. Whenever α stays above
a positive constant along a subsequence, the small-r condition eventually
holds there. Thus no admissible preparations can hide that subsequence.

## Realisation with distinct log-prime rates

For each m choose m distinct primes. Every open box of phases is reached
at arbitrarily late elapsed times. To see this, for target angles θ_j use

    P_N(t) = Π_j ((1+cos(t log p_j−θ_j))/2)^N.

In the finite exponential expansion every nonconstant frequency is
nonzero by unique factorisation. Averaging over a long interval removes
each such term by direct integration, leaving the mean
[binom(2N,N)/4^N]^m ≥ (2N+1)^(−m). Outside a fixed box of angular
half-width ε in (0,π), P_N ≤ cos(ε/2)^(2N), smaller than the mean for
large N. The same argument works after any starting time.

Choose targets 1/m with half-width 1/(2m). Then r ≤ 3/(2√m) and
α ≤ 3/√m. Alternatively target 1/m on the first coordinate and zero
elsewhere with half-width 1/m². Then r tends to zero and α tends to one.
Both regimes therefore occur for the same list of rates at each m.
The proof gives no practical waiting-time estimate or spontaneous
preparation mechanism. It assumes an elapsed-time parameter.

[Lean](PhaseEcho.lean) covers the displacement change, telescoping sum,
reflection identity and pointwise loss inequality. The distributional
argument and prime-rate realisation are analytical. [Checks](test_echo_diffuse.py)
enumerate every triple across three eight-control blocks and test the
unequal-advance variance accounting by quadrature.

[Fixed preparations](ECHO_SIGNS.md) give a complementary result when
the initial law is chosen before the signs of the advances.
