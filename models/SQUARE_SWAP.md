# The exact cost of going around the triangle

In the [private cue game](SQUARE_CUE.md) Bob may choose a different plane for each cue. Alice does not see the cue. The balanced two-edge experiment has exact optimum $(P+Q)/2$, halfway between the planar and ideal win rates. In any maximizing deterministic choice of the three cue frames, **the three planes coincide**.

Consequently the exact maximum with a budget $g$ on the probability of guessing the pair **before** Bob receives his vertex is

$$
P+(Q-P)\min(1,3(g-1/3)).
$$

This closes the remaining case in the [earlier estimate](SQUARE_TURN.md). The same fixed-plane strategies attain the full tradeoff, including for the post-vertex budget.

## An edge estimate

Use the [ordered frames](SQUARE_TURN.md#a-loop-of-ordered-frames) from the balanced part. For one edge write $S=(u,v)/\sqrt2$ and $T=(v',u')/\sqrt2$ where the two centers are $u,u'$ and the corresponding leaves are $v,v'$. Round each leaf to the nearer perpendicular in its own plane. Call the rounded vectors $S_0,T_0$ and their angle $d$. Either sign is allowed at a tie.

Write $F$ for the optimal normalized edge correlation, so the success probability is $1/2+F\sqrt2/4$. We claim

$$
F ≤ \frac{1+\cos(\min(d,π/2)/2)}2.
$$

Take the orthogonal sum and difference coordinates $(p,q)↦(p+q,p-q)/\sqrt2$. In these coordinates write

$$
S=(\cos(π/4+a)U,\sin(π/4+a)V),\qquad
T=(\cos(π/4+b)U',\sin(π/4+b)V').
$$

Here $π/2+2a$ is the angle between $u,v$, and similarly for $b$. Each capitalized pair is orthonormal. In the same coordinates $S_0=(U_0,V_0)/\sqrt2$ and $T_0=(U'_0,V'_0)/\sqrt2$. The column frame $[U,V]$ equals $[U_0,V_0]R(-a)$ for the ordinary plane rotation matrix. Indeed $U=\cos a\,U_0-\sin a\,V_0$ by the half-angle formula. For $T$ the reversed component order changes the sign of the second column, giving $[U',V']=[U'_0,V'_0]R(b)$. Degenerate leaves follow by one-sided limits with the chosen rounding.

Set $s=a+b$, $m=\sin s$, $k=\cos s$, $l=\cos(a-b)$ and $B=m/(1+k)$. We have $|m|≤l≤1$ because $|a|,|b|≤π/4$. Assume $k>0$ by continuity. Write $C+D=U\cdot U'$ and $C-D=V\cdot V'$. The two components of $S+T$ have squared lengths

$$
X^2=1-ml+(l-m)(C+D),\qquad Y^2=1+ml+(l+m)(C-D).
$$

The two-setting norm bound gives $F≤(X+Y)/(2\sqrt2)$, attainable on a Bell pair. Apply weighted Cauchy–Schwarz with weights $\sqrt{1-m},\sqrt{1+m}$ to get

$$
F^2 ≤ \frac{1+k}{4k}\left[1-Bml+(l-Bm)C+(Bl-m)D\right].
$$

## Why changing planes cannot help

The bracket is affine in $l$. Treat its two endpoints at fixed $s$ and fixed rounded overlap matrix $M=[U_0,V_0]^T[U'_0,V'_0]$. The unrounded overlap is $R(a)M R(b)$. Its half trace $C$ depends on $s$ alone for fixed $M$, but $D$ may depend on the difference of the angles. In the affine interpolation **hold the actual C and D fixed**. The endpoint evaluations are algebraic bounds and need not themselves correspond to frames at those endpoint angles.

* At $l=|m|$ one of the two overlap coefficients vanishes. Bounding the other dot product by one gives $(1+|m|)(1+k)/4≤(1+1/\sqrt2)^2/4$ for the entire right side, by $m^2+k^2=1$.
* At $l=1$ the expression reduces to $(1+k)(1+C-BD)/4$. This is affine in $M$ with both angles fixed. Since $M$ is a contraction it is a convex combination of orthogonal matrices. To see this, take its singular value decomposition and realize each diagonal singular value as the mean of a random sign.

For a rotation $M=R(r)$ we have $C=\cos(r+s)$, $D=0$. The expression is $\cos^2(s/2)\cos^2((r+s)/2)$, bounded by $(1+|\cos(r/2)|)^2/4$ by the product-to-sum identity. For a reflection, $C=0$ and $|D|≤1$, giving at most $(1+k+|m|)/4≤(1+\sqrt2)/4$. Both are bounded by

$$
H(z)=\frac{(1+\sqrt{(1+z)/2})^2}{4},\qquad z=\operatorname{tr}(M)/2,
$$

since reflections have trace zero. This function is concave, so the estimate survives taking the convex combination. For the actual matrix $z=\cos d$. Combining the two endpoint bounds gives $F^2≤\max(H(0),H(\cos d))$, proving the claim.

## Equality and the information budget

The [three signed swaps](SQUARE_TURN.md#closing-the-triangle) imply $\sum d≥π/2$. Clipping each distance at $π/2$ preserves this lower bound. Concavity of cosine now gives a mean normalized correlation at most $(1+\cos(π/12))/2$, exactly the claimed midpoint. Centers at 0°, 120°, 240° with leaves at signed offsets ±105° toward the adjacent centers attain it. Each averaged axis has length $\cos(π/24)$ and each averaged pair has angle 105°, giving $F=\cos^2(π/24)$.

Equality requires all clipped distances equal to $π/6$, hence all original distances equal to $π/6$. The lower interpolation endpoint is then strictly suboptimal, forcing $l=1$. No reflection can occur with positive weight in the orthogonal decomposition because its bound is strict. A convex combination of two-dimensional rotations is a scalar multiple of a rotation. The two frame planes in three-space intersect in a line, so the largest singular value of their overlap is one. The scalar multiple must therefore be orthogonal and the planes coincide. Applying this to every edge gives a single common plane.

Finally the [channel decomposition](SQUARE_CUE.md#why-hiding-the-cue-changes-the-answer) bounds the loss in units $Q-P$ below by $a+t/2≥2-3g$, now using $a$ for the uniform mass and $t$ for the balanced mass. The prior time-sharing construction attains the line. This argument also gives the earlier post-vertex result. It assumes pair-only cues and a state independent of the cue draw.

## A quantitative test of plane alignment

Let $n_i$ be a unit normal to each cue plane. In the orthogonal decomposition of $M$, let $w$ be the mass on reflections. Averaged rotations and reflections are respectively conformal and anticonformal maps of the plane. Write their weighted sum on complex numbers as $z↦p z+q\bar z$ with $|p|≤1-w$ and $|q|≤w$. The operator norm is $|p|+|q|$ by aligning the phases. As the planes intersect this norm is one, so $|q|=w$ and $|p|=1-w$. Hence $\det M=1-2w$, and $|\det M|=|n_i\cdot n_j|$ by the cross product identity.

A reflection loses at least $H(0)-(1+\sqrt2)/4=1/8$ in the squared bound. Thus the upper interpolation endpoint is at most $H(\cos d)-(1-|n_i\cdot n_j|)/16$. Passing from square to square root costs at most a factor of two in the deficit since the scores are at most one. Write $x=\min(d,π/2)$ and let $T$ be the tangent to $(1+\cos(x/2))/2$ at $π/6$. Even the lower interpolation endpoint after taking its square root fits below $T(x)-1/32$, since

$$
T(π/2)=(1+\cos(π/12))/2-π\sin(π/12)/12 > (1+1/\sqrt2)/2+1/32 .
$$

Consequently for the balanced experiment

$$
\frac{P+Q}2-p_{\rm win} ≥ \frac{\sqrt2}{128}\operatorname{mean}_{i<j}(1-|n_i\cdot n_j|).
$$

Here we average the tangent bounds using the clipped angle sum. Random frames use the same coupling by independent pre-sampling as the loop argument. This controls alignment of planes within a round, permitting the common plane to drift between rounds.

The [numerical checks](test_square_turn.py) cover 33,856 interpolation cases, 181 tilts, 300 independently sampled triples and 300 perturbations of the attaining configuration. They test the edge and alignment estimates. The proof is written mathematics.

The [weighted ring extension](SQUARE_RING.md) gives the exact cost for any odd cycle and compares that cost with oscillator calibration sensitivity.

[Lean](SquareSwap.lean) checks the weighted inequality after clearing denominators, both interpolation endpoint calculations, the sign change and affine interpolation. The frame preparation, orthogonal decomposition and angular argument remain written mathematics.
