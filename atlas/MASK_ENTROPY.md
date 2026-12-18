# What minimising shared information forces

Keep the [late-query model](LATE_QUERY.md) with fixed d and the same
leading path entropy budget. Let X and Y be the full register after
rounds floor(m/3) and floor(2m/3). Measure the information carried across
this separation by I(X;Y) in bits. This is an additional optimisation
criterion. It is distinct from physical work, peak memory or total loss.

**Result.** The least possible limiting shared information is

    min H(B₁,…,B_d) subject to Pr(Bⱼ = 1) = αⱼ.

Specifically, the liminf for every admissible sequence is bounded below
by this minimum, and some sequence converges to it. The optimisation
ranges over joint laws of binary flags. When targets are all p ≠ 1/2,
attaining it forces joint phase coverage even for arbitrarily small
fixed p > 0. Unequal targets can give identical optima with different
joint geometries.

## From register states to flags

Let C be the vector of active path indicators from the late-query proof.
Each marginal tends to αⱼ. Each flag has an early and a late predictor:
the transition test in that proof has vanishing mean error across rounds,
so choose one good test in the first quarter and one in the last quarter.
They agree with high probability. At either interior register, the earlier
test is measurable from past inputs and the later test depends on fresh
angles and the current state. Conditional independence given the register
implies that majority prediction of the late test from that register is
at least as accurate as the early test in predicting it. Thus C can be
decoded from X and separately from Y with vanishing error by a union bound.

Since d is fixed, both H(C|X) and H(C|Y) vanish: encode the error indicator
and, on error, the true d-bit mask. The chain rule gives

    I(X;Y) ≥ H(C) − H(C|X) − H(C|Y).

Compactness of the probability simplex and continuity of finite entropy
give the claimed lower bound along any subsequence. This argument does
not assume that C is a function of either state at finite m.

## Attainment

Choose any minimising law. Use the W-bin construction in the late-query
note. Round its probabilities to counts of first digits totalling W, with
bounded count error for fixed d. Change zeros to ones as necessary to
reach ceil(W αⱼ/q) active digits per stream, where q = sinc(π/W)^m → 1.
Only o(W) entries change. Keep this mask and update the active cyclic
sums. This meets all targets and the leading path budget.

One fresh round randomises every active register uniformly, independently
of its previous value conditional on the mask. Therefore X and Y share
exactly the mask entropy for this construction. Its limit is the minimum.

## Equal targets and a stability bound

Joint entropy is at least h₂(p), achieved by a single shared flag. At
equality every other flag is a deterministic function of the first.
For interior p ≠ 1/2 only the identity preserves the same bias. Hence every
limiting optimal law is the all-equal one. Simultaneous activity tends to p.
Replacing the joint event by its early predictor as in the late-query
proof gives joint Haar coverage and the persistent torus conclusion.
For p = 1/2 complementary flags also work, so the same inference fails.
The result assumes fixed interior targets and is not uniform near 1/2.
Sharing activity can increase peak storage: in the cyclic construction
all d registers must be available at once on active paths, whereas
disjoint activity can reuse a register. No worst-case space cap is imposed.

For exact common marginals p and excess entropy at most s bits, suppose
s < 2 min(p,1−p,|1−2p|). In each pair with flag one, both off-diagonal
probabilities equal x. The best error predicting the other flag from
the first is min(1−p−x,x) + min(x,p−x). This is at most s/2 by the
binary entropy chord bound h₂(t) ≥ 2 min(t,1−t). The smallness condition
rules out constant and complementary predictors, so 4x ≤ s. By a union
bound simultaneous activity is at least p−(d−1)s/4. This applies directly
to limiting laws, not to unequal finite rounding errors.

At p = 0.4 two disjoint activity intervals give limiting mask masses (0.2,0.4,0.4)
on 00,01,10. They use 1.52193 bits versus 0.97095 for the shared schedule.

## Identical performance and cost can still conceal different geometry

For targets (1/5,2/5,4/5) exact vertex enumeration gives two minimisers.

| Mask | Law A | Law B |
|---|---:|---:|
| 001 | 3/5 | 3/5 |
| 010 | 1/5 | 0 |
| 011 | 0 | 1/5 |
| 110 | 0 | 1/5 |
| 111 | 1/5 | 0 |

Both cost 1.370951 bits in the limit. Law A admits all streams together
with limiting probability 1/5. Law B can keep 111 absent even during
finite rounding. For required active counts a,b,c assign counts W−c,
a+c−W, b+c−W, 2W−a−b−c to 110,101,011,001 respectively. These are
nonnegative for sufficiently large m because a+c ≥ W and the other
limiting inequalities have slack. Thus no state after mask selection has
high harmonic strength in every mode in the second construction.

[Enumeration](mask_entropy.py) solves the normalisation and marginal
constraints on every full-rank choice of d+1 columns. A vertex has
independent positive columns (otherwise perturb both ways), extendible
to a basis. Strict concavity excludes nonvertex minima. For common
denominator N, maximising the integer product of counts raised to their
counts minimises entropy exactly. [Tests](test_mask_entropy.py) also check
cross-round information by enumerating inputs and verify finite schedules.
[Lean](PhaseParity.lean) checks the shared-information algebra and the
pairwise risk implication. The asymptotic argument is analytic.

[Peak width](PEAK_WIDTH.md) quantifies the price of simultaneous activation under a hard state cap.
