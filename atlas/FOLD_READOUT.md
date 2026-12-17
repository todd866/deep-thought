# Which phase averages control concentration?

The [phase slice example](PHASE_SLICE.md) allows an arbitrary single
phase and fails for a particular pair of phases. How a record combines
available phases changes that answer. All bounds below are uniform over
smooth spatially rapidly decaying fields. They compare configurations,
without assuming a chronology.

## Exact test for a fixed record

For a probability measure μ on m phase circles let TμU(x) be the average
of U(x,θ) against μ. With unit circles and integer Fourier indices set

    S(R) = Σ_{|n| ≤ R} |μ̂(n)|²,       R ≥ 1.

Then ‖TμU‖₃ ≤ C ‖U‖_{H¹(ℝ³ × Tᵐ)} for some fixed C **if and only if**
S(R) ≤ K R for some K and all R. This includes fields divergence-free
in x. The measure is fixed across x.

For sufficiency put r = √(1+|ξ|²) in spatial Fourier space. The sum of
|μ̂(n)|²/(r²+|n|²) is at most K/r inside radius r. On the annulus from
2ʲr to 2ʲ⁺¹r it is at most 2K/(2ʲr). Summing gives at most 5K/r.
Cauchy–Schwarz in n, followed by integration against r dξ, controls the
H^{1/2} norm of the average. Apply the [fractional Sobolev embedding](https://arxiv.org/abs/1104.4345)
in three spatial dimensions. Fixed Fourier convention factors affect
only the constant.

For necessity use the real trigonometric polynomial with Fourier
coefficients μ̂(n)/√S(R) on that ball and zero elsewhere, with the
negative-exponent convention for μ̂. Its L² norm is one, its derivative
norm at most 2πR, and its μ average √S(R). Multiply by
R^(3/2) φ(Rx) for a fixed nonzero smooth compactly supported
divergence-free bump φ. The joint H¹ norm is O(R) and the recorded
L³ norm is √(R S(R)) ‖φ‖₃. This forces the claimed bound.

## How a fold changes averaging

Fix one phase and average the remaining ones against ν, so μ = δ × ν.
The criterion is now exactly that ν has a square-integrable density.
Indeed, each remaining index inside radius R/2 has order R copies
inside the full ball, and no index has more than 2R+1 copies.
Use Parseval and uniqueness of Fourier coefficients of finite measures.

For two phases take ν from y = t² for uniform t on [−1,1]. The density
1/(2√y) is integrable but its square has a logarithmically divergent
integral. Uniform averaging in y would work. Averaging uniformly in t
and reading via the fold fails the uniform bound. No individual smooth
field is singular by this argument.

## Resolution experiment

Replace ν by its constant density on each recorded bin. A bin of
mass p and width a contributes p²/a to squared density norm. This is
the exact squared gain of averaging from L² in y to a scalar, attained
by a normalised copy of the density. The optimal joint H¹ to spatial
L³ gain is comparable up to fixed constants by the preceding proof.

After n refinements keep the tail [0,4⁻ⁿ] and all n successive shells
between powers of 1/4. The tail contributes one. Each shell contributes
one third. The squared density norm is exactly 1+n/3. More generally
splitting a bin into masses p,q and widths a,b increases that norm by
(pb−qa)²/(ab(a+b)). Only equal sub-bin densities leave it unchanged.

[FoldReadout.lean](FoldReadout.lean) proves the bin identities and exact
fold gain. [Rational tests](test_fold_readout.py) compare linear, quadratic
and cubic maps through 40 refinements. The continuous criterion above is
on paper. Neither the choice of measurement nor a physical mechanism
implementing it follows from the dimension of the phase space.
