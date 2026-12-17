# Every triple can agree while collective detectability disappears

Keep the [two noisy phase readings](ECHO_NOISE.md), the uniform initial
X independent of the controls, and the same drift

    D = Σ u_j,     u_j = A(z_j+d_j) − A(z_j),     A(z) = arctan(√3 sin z).

Only the joint preparation of the controls changes. Assume uniform circle
marginals, r² = Σ d_j² and 0 < r, σ ≤ 1/16. Advantage means success
above 1/2 for equal odds of motion and replay.

**Four is the least order of independence guaranteeing the earlier
dimension-uniform scaling over all such preparations.** Four-wise
independence suffices. Three-wise independence permits vanishing
advantage at fixed r = σ, even with both full phase readings. This
threshold concerns a sufficient assumption for a class of laws.
Individual dependent laws can do well with much weaker assumptions.

## Four coordinates suffice for the lower bound

If every set of at most four controls is independent, the first four
moments of D agree with those under full independence. Each monomial
in the expansion involves at most four distinct coordinates. The earlier
single-coordinate estimates give

    0.4 r² ≤ E D² ≤ 3r²,       E D⁴ ≤ 27 r⁴.

Indeed each fourth moment is at most 9 d_j⁴ by the displacement bound.
The only other surviving terms are 6 E u_i² E u_j² for i < j. The
upper bound from the Gaussian density expansion only uses zero mean
and the second moment, hence still applies.

Take M = max(r,σ), B = floor(1/(16M)), W = B²r² ≤ 1/256.
For all x, 4(1−cos x) ≥ x²−x⁴ by the small-angle bound on [−1,1]
and nonnegativity outside. Consequently

    E[1−cos(BD)] ≥ (0.4 W − 27 W²)/4 ≥ W/16.

The binary sensor series uses only uniform X independent of D and the
noise law. Its first term and B ≥ 1/(32M) give advantage at least
exp(−1/256) min(1,r²/σ²)/(8192π²). No independence beyond the four
moments enters this step.

## A three-wise independent preparation

Let q = 2^k, m = q³, k ≥ 1. Give all m controls the same residual
d = r/√m. Index them by binary vectors v of length 3k. Draw a uniform
binary k by 3k matrix H and independent uniform k-bit offset b. Use
the bits Hv + b over F₂ as a bin label in {0,…,q−1}. Draw z_v uniformly
within that bin of the circle using independent within-bin randomness.
This is a single initial draw. At readback the same phase advances by d.
The matrix acts on oscillator labels only.

For three distinct inputs the two differences from the first are
linearly independent over F₂. Each row gives two independent fair bits
on those differences, and the offset independently randomises the first
label. Thus any three phases are exactly independent uniform, including
their within-bin locations. A parallelogram of four labels has XOR zero.

Except with probability at most (q−1)/m, H has full row rank. Each
nonzero left vector annihilates H with probability 1/m, so take a union
bound. Given any full-rank H and b, every bin occurs equally often.
The conditional mean of D is zero since the bin means average to the
circle mean of a periodic difference. Conditional increments are
independent because the within-bin draws are independent.

The angular derivative of A(z+d)−A(z) has magnitude at most 7|d|/2.
Indeed differentiating A twice gives the bound (1+6)/2 using
|t|/(1+t²) ≤ 1/2 for t = √3 sin z. A Lipschitz map multiplies variance
by at most its squared Lipschitz constant, by taking two independent
copies. Uniform bin variance is π²/(3q²). Thus

    Var(D | H,b) ≤ 49π² r²/(12q²)     on full rank.

Apply the Gaussian upper bound conditionally, allowing advantage 1/2
on rank failure. Revealing H,b could only help the observer. Even so,

    advantage ≤ (q−1)/(2m) + 49π² r²/(96 q² σ²).

At r = σ this is O(m^(−2/3)). In contrast, the unconditional variance
is still at least 0.4r² by pair independence. Rare rank failures carry
the missing second moment. A variance alone can badly overstate how
often a collective change is detectable.

The effect persists with a smooth positive joint density. Add independent
wrapped Gaussian offsets of standard deviation 1/q to the initial phases,
once per preparation. Triples remain uniform independent and the bin
means still average to zero by translation invariance. Before wrapping,
the within-bin variance becomes (π²/3+1)/q², giving the same order.
This uses the periodic increment as a Lipschitz function on the real line.

## Scope and checks

Equal advances are a deliberate test of the general residual bound.
They arise with equal rates. No exact coincidence of log-prime advances
is assumed. The observation is of X alone at two instants. Direct
inspection of the controls or a trajectory is a different experiment.

[Lean](PhaseEcho.lean) checks the fourth moment induction step, global
quartic inequality and finite weighted moment implication. The continuous
law, combinatorics and statistical argument above are analytical.
[Tests](test_echo_triples.py) enumerate every triple for eight controls
and all linear maps for eight and 64 controls. They check conditional
variance by quadrature and the moment identity on a five-sign parity law.

For an explicit separation take q = 1024 and r = σ = 1/32. Even with
smoothing, the three-wise construction has advantage below 7 parts per
million. The fully independent preparation with identical triples has
advantage above 12 parts per million using the binary sensor alone.
These are conservative guarantees at m = 2³⁰, checked by rational
arithmetic with π² < 10 and exp(−1/256) ≥ 255/256. They do not estimate
the smallest separating population.

[Unequal advances](ECHO_DIFFUSE.md) give a criterion for when three-wise
independent preparations can hide motion, including log-prime examples.
