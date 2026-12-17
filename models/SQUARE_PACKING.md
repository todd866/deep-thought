# Finite precision changes the dimension test

Use the [vector payoff](SQUARE_MATCHING.md) and $0<ρ≤1/8$. Fix $n≥3$ labeled unit vectors in a cone of half-angle $\arcsin ρ$ about a common axis. For **each** pair separately require an alternative in that cone changing its score by at least $ρ/16$, with every other score changing by at most $ρ/256$.

**The minimum ambient dimension is $Θ(\log n)$ for this test.** The constants are independent of $ρ$. With exactly zero change allowed on every other pair, the [kernel criterion](SQUARE_CONE.md) instead forces dimension at least $n-1$. The latter is a necessary bound and does not assert the same signal constant is attainable at that dimension.

## Lower bound from separation

Write $d(u,v)=\sqrt{1-(u·v)^2}$. This is the Frobenius distance between the rank-one projectors divided by $\sqrt2$, so it obeys the triangle inequality. The payoff as a function of $d$ has derivative $1/(16\sqrt{1+d})$ between $1/24$ and $1/16$.

Take any $i,k$ and a third label $j$. Change the score of $ij$ as required. Write $d,d'$ for the old and new distances of $ik$, and $e=ρ/256$. Then $d'≤d+24e$. Comparing $ij$ to $kj$ before and after gives
$$ρ/16≤d/16+e+d'/16,\qquad d≥27ρ/64.$$
Euclidean distance dominates projector distance for unit vectors. All centers lie in a Euclidean ball of radius $\sqrt2ρ$ around the axis vector. Open balls of radius $27ρ/128$ about them are disjoint. Volume comparison in dimension $D$ gives
$$n≤(1+128\sqrt2/27)^D<8^D.$$

## Upper bound from binary labels

Take $k=⌈\log_2 n⌉$ bits per label. Draw a binary linear map to $m$ bits using independent fair matrix entries. Map each output bit to a sign divided by $\sqrt m$, giving unit vectors $c_i$. For every nonzero input difference, the output has independent fair bits. The corresponding dot is the mean of $m$ independent signs. The exponential bound $2\exp(-m/2048)$ for exceeding $1/32$ in absolute value follows by the [Bernoulli calculation](SQUARE_SHOTS.md#upper-bounds). Union over $2^k-1$ differences gives existence for $m=⌈2048\log(8n)⌉$.

Set $u_i=(\sqrt{1-ρ^2},ρc_i)$. Every distinct pair has transverse dot $|z|≤1/32$. Its projector distance $s$ satisfies
$$s^2=ρ^2(1-z)(2-ρ^2(1-z)),\qquad 11ρ/8≤s≤3ρ/2.$$
For two transverse dots $z,w$ with distances $s,t$, subtract the squares and divide by $s+t$ to obtain $|s-t|≤ρ|z-w|$. Consequently all distinct scores lie in a band of width at most $ρ/256$. Their excess over the coincident score is $s/(8(\sqrt{1+s}+1))>ρ/16$ since $s≤3/16$.

To change just one pair above tolerance, replace one endpoint by a copy of the other. Every other pair still uses different codewords. Only the selected pair leaves the band. All directions remain in the original cone.

## A checkable finite example

The [generator](square_packing.py) has 15 input bits and 1024 output bits. Its columns concatenate five-bit words $x,y$ and their binary polynomial product modulo $X^5+X^2+1$. No field assumption is needed for verification. All 32,767 nonzero input differences have dot numerators in the following table.

| Numerator over 1024 | Number of differences |
|---:|---:|
| −32 | 15,376 |
| 0 | 1,023 |
| 32 | 16,368 |

Each difference represents 16,384 unordered pairs by linearity. Hence this certificate covers all 536,854,528 pairs of 32,768 labels in 1,025 ambient dimensions including the common axis. The [tests](test_square_packing.py) enumerate the differences by two methods and detect a deliberately duplicated generator row. Integer verification covers the transverse geometry. The score evaluations are numerical checks of the analytic inequalities.

## What a noisy observer can infer

A fixed systematic error of at most $ρ/256$ can report the baseline table on all unaffected pairs and the true new score on the selected pair. On the baseline transcript a deterministic observer must inspect every pair to guarantee simultaneous accuracy better than $ρ/32$. Otherwise an omitted pair admits the same transcript with incompatible target scores. This does not give the same lower bound for fresh unbiased trials, which can reveal smaller changes through repetition.

[Lean](SquarePacking.lean) checks the separation arithmetic, the chord bounds and their spread given the scalar identities. The dimension argument and observation model are written mathematics.

## Holding the signal and cone fixed

An exact comparison is possible at signal $ρ/288$ in the same cone of half-angle $\arcsin ρ$. With zero incidental change the minimum dimension is precisely $n-1$. The [balanced construction](SQUARE_RESIDUAL.md) at scale $ρ/3$ achieves the required signal and keeps all alternatives within angle $ρ$. The kernel criterion supplies necessity. Allowing incidental change $ρ/4608$ gives minimum dimension $Θ(\log n)$ by using the binary construction at scale $ρ/18$. The separation proof at that scale gives distance at least $27ρ/(64·18)$ and the packing calculation still uses the original cone, changing only its constant. Thus only the tolerated change elsewhere needs to vary.

The [variable tolerance calculation](SQUARE_STRAIN.md) gives matching dimension orders when the incidental tolerance relative to the target is a fixed power of the inverse population size.
