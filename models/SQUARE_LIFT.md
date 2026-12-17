# Both players can use all four replies. The direction of feedback matters.

The [two cycle transitions](SQUARE_AZIMUTH.md) persist with **all legal replies on both sides**. Take four [quarter-turn pairs](SQUARE_CONJUGATE.md) with sign probabilities (1+c∏sⱼ)/16 for 0 ≤ c ≤ 1. The questions are uniform and independent. There are no messages between players, no extra shared entanglement and no postselection. Shared classical coins are free.

* Alice makes any finite-outcome measurement on 12, then any such measurement on 34, possibly depending on her first outcome.
* Bob makes any finite-outcome measurement on site 1. On sites 2,3,4 he measures individual equatorial axes X cos θ + Y sin θ. He can choose all three angles using his question and first outcome.
* Each returns any legal triple computed from local information. The two stages exchange only classical outcomes. These rules include simultaneous choices.

The optimal win probability is exactly

$$W(c)=\max\{8/9, (7+\sqrt2 c)/9, (12+3\sqrt3 c)/18\}.$$

The [existing plan](SQUARE_AZIMUTH.md) gives the lower bound without feedback. In contrast, allowing Alice to measure 34 first and send one sign to 12 gives a plan scoring (7+√(1+c²))/9. This **strictly beats the entire forward menu for 0<c<12√3/23**. For example at c=1/2 it wins about 90.20% against 88.89%. This comparison does not optimize the reverse menu. Bob's site 1 is distinguished, so exchanging Alice's blocks while leaving Bob's apparatus fixed changes which part of their shared state can guide the choice.

## Condition on outcomes that can be sampled in advance

In computational order, only matching strings |w,w⟩ occur. The diagonal weights are 1/16 and the matrix entry to the bitwise complement is c(−1)^|w|/16 by averaging the signs. Therefore one can first project Alice's blocks onto their computational parity sectors without affecting any answer law. Give the two labels α,β to both players for an upper bound. They are independent fair bits. In a sector the four strings are

$$w=(l,l⊕α,k,k⊕β).$$

Write Alice's compressed first effect as p times a matrix with diagonal 1±z and lower off-diagonal u. Bob's first effect has corresponding data q,w₀,v. Alice's compressed second effect has data e,d,h. Here u,v,h are complex and |u|² ≤ 1−z², |v|² ≤ 1−w₀² and |h|≤1. Drop zero effects. Each normalized trace weight sums to one over its measurement, and every other coordinate has weighted mean zero.

Let R be the product of Bob's last three signs. Conditional on the sectors, the joint probability of these three effects and a specified triple of signs is

$$\frac{pqe}{8}\left[1+zw₀+cR\,\mathrm{Re}(uvD)\,\mathrm{Re}(hE)\right],$$

where D=(−1)^α exp(i(−1)^α θ₂) and E=(−1)^β exp(i(θ₃+(−1)^β θ₄)). Indeed the diagonal sum averages the two first-site biases. In the complement term summing over l and k separately pairs each product with its conjugate. This factorization uses the absence of Z components on Bob's last three axes.

The first two outcomes thus have mass pq(1+zw₀). Sample a common fair sign s, then sample first outcomes for every question independently given s with probabilities p(1+sz) and q(1+sw₀). These quantities are nonnegative and normalized. Mixing over s gives the required mass for every question pair. Condition on the resulting table without conditioning the remaining probabilities on s. In particular the remaining law for each pair is the original conditional law given its two first outcomes. This constructs a mixture of conditional experiments, with no requirement that the table describe jointly measurable quantum observables.

## Lift the conditional correlations into one inner-product space

The normalized cross coefficient is Re(uvD)/(1+zw₀). Identify complex numbers with real two-vectors. Assign the two sequences

$$a=(zⁿu)_{n≥0},\qquad b=((-w₀)ⁿ\overline{vD})_{n≥0}.$$

Their real inner product gives exactly the coefficient by geometric summation. Squared norms are at most one by the two disk inequalities. At a pole the transverse coordinate vanishes, so use the zero sequence. A pair with zero denominator has zero sampling probability. Only finitely many vectors occur in a fixed table, so their finite-dimensional span suffices.

Bob's first two spectator signs are uniform independent coins given the table, even jointly with Alice's remaining outcome after summing over R. Fix such coins separately for each column. Bob's answer is now a function of R alone in each column, with R fair. For an Alice row and a Bob column let

$$A_h=a⊗h,\qquad B=b⊗\overline E.$$

These are real Hilbert-space tensors of norm at most one. The joint law of Alice's last outcome and R is

$$e[1+cR⟨A_h,B⟩]/2.$$

In particular the A vectors have weighted mean zero on each row, and each conditional experiment is nonsignalling. The geometric series supplies the same vectors across all nine comparisons. Bounding each coefficient separately would lose this constraint.

## Finish the game after conditioning

Bob now has at most two answers per question. Use the [fixed-target reductions](SQUARE_ASYMMETRIC.md#reduce-the-layout). They depend only on the reply parities and still work after conditioning. When a leaf column is made constant, both its variable entries become fixed. If both players use binary menus, the [path and cycle argument](SQUARE_AZIMUTH.md#why-arbitrary-reply-pairs-reduce-to-cycles) applies. Each varying intersection on a cycle has correlation c times a signed inner product of unit-ball vectors, since Alice's binary outcome sign f gives the vector ∑e f(h)A_h. A frustrated cycle of length n has correlation sum at most n c cos(π/n) by the signed shift bound. Other cells contribute at most one. This gives W(c).

Only the layout with two fully varying rows and one fixed row remains. On either varying row write s for Alice's legal triple and T_s=∑sⱼBⱼ, absorbing Bob's sign conventions. The row score is c times the mean inner product of A_h with T_s. Subtract the mean of T_s and apply Cauchy–Schwarz. Two different legal triples differ at two positions, hence their T vectors have distance at most four. For independent draws s,s′ the variance is half the mean squared distance, at most 8(1−∑Pr(s)²) ≤ 6. Each row contributes at most c√6. Thus the total is at most 3+2c√6 ≤ 3+3√3 c, covered by the six-cell plan. Averaging over the table preserves the ceiling.

## Reverse the sign

Bob uses Z₁ and XXXX in the [four-cell embedding](REPLAN.md). Alice measures V=Y₃Y₄ first and sends the sign v to her first block. There she measures (Z₁±cvY₁Y₂)/√(1+c²), choosing the sign by row. The resulting CHSH sum is 2√(1+c²). This beats the classical branch for c>0 and the four-cell branch for c<1. Comparing with the six-cell branch gives the stated strict interval. No communication between parties is involved. Arbitrary non-equatorial axes on Bob's last three sites, coherent memory across blocks and additional entanglement remain outside the bound.

[Tests](test_square_lift.py) compare the [sector formula](square_lift.py) with direct state contraction on 2,592 combinations of outcomes and settings, check the first marginal and geometric identity, and test the directional crossover. The contraction comparison uses floating point. The upper bound is a written proof.

[With two final replies for Bob](SQUARE_BACKWARD.md), the reverse optimum is exact even if Alice can measure her entire system jointly.
