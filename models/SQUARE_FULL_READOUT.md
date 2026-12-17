# What even complete pair data can hide

Use the [fixed-label model](SQUARE_TREE_RADIUS.md) with $n≥3$, $q_i=iπ/n$, centered real deviations $x$ and $‖x‖_∞≤r$. The observations are exact expected pair payoffs at one instant. Put
$$m=n/\gcd(2,n),\qquad R=\fracπ4(1-1/m).$$

**All labeled pairs determine every preparation for $r<R$. At $r=R$ they do so exactly for $n=3,4$. For $r>R$ uniqueness fails.** At most $2n-3$ adaptively chosen pairs recover all the information in the full set. In particular the common closed radius over all populations is $π/8$ (attained at four lines), twice the common radius for trees. At eight lines the threshold rises from $π/16$ to $3π/16$, with ambiguity at the latter endpoint.

## Why a local ambiguity must be global

Write $u$ for a pair separation. The periodic payoff satisfies
$$f(u)=\frac12+\frac{\sqrt2+\sqrt{1+|\sin u|}}8.$$
Consequently two separations give the same score exactly when they agree up to sign modulo $π$. Compare preparations $x,y$. On the circle modulo $π$ set $a_i=x_i-y_i$ and $b_i=2q_i+x_i+y_i$. For every pair either $a_i=a_j$ or $b_i=b_j$. If two $a$ values differ, the corresponding $b$ values agree and every third vertex must share that $b$ with at least one of them. Thus either all $a$ agree (rotation) or all $b$ agree (reflection). Each alternative also suffices.

For $r<π/4$, all real $a_i$ lie in an interval of length $4r<π$, so rotation forces exact equality by centering. Reflection requires the sums $x_i+y_i$ to lift a translated regular grid of $m$ residues modulo $π$, each repeated $n/m$ times. The shortest covering arc has length $π-π/m=4R$, since every gap is $π/m$. The available interval $[-2r,2r]$ therefore requires $r≥R$.

At equality both endpoints must occur, with $x_i=y_i=±R$ there. Only $(m-2)n/m$ interior coordinates remain. For three or four lines this leaves at most one, fixed by centering. Otherwise there are at least two. Indeed with $g=\gcd(2,n)$ set
$$z_i=R-\frac{π}{2m}((2i/g)\bmod m).$$
This vector is centered and $2q_i+2z_i$ is constant modulo $π$. Choose two interior indices and add a sufficiently small opposite increment to those coordinates in $z$ to obtain $x$, subtracting it to obtain $y$. The two preparations reflect and have identical scores. For $r>R$ any two indices have slack, giving witnesses also at three and four lines. At the endpoint for $n≥5$ the perturbations include a ball of dimension $(m-2)n/m-1$ in the centered interior subspace. Each opposite pair agrees in score. Distinct pairs need not share a score record.

## Adaptive recovery

The scores determine the Gram matrix of the unit vectors at doubled angles, since $\cos(2u)=1-2|\sin u|^2$. Query every pair incident to vertex zero. Rotate its vector to $(1,0)$, giving all first coordinates $c_i$. Pick a pivot maximizing $1-c_i^2$. If the maximum vanishes all second coordinates vanish. Otherwise choose the pivot height $s_p=\sqrt{1-c_p^2}$ and query its remaining $n-2$ pairs. Their dot products give $s_i=(G_{pi}-c_pc_i)/s_p$. These coordinates generate every missing score. Reflection negates all heights.

For each orientation halve the angles relative to zero and subtract $q_i$. Lift modulo $π$ into $[-π/2,π/2)$ to recover $x_i-x_0$, then subtract the mean and filter by radius. For $r<π/4$ every admissible difference lies strictly in that lift interval. The [implementation](square_full_readout.py) assumes consistent model scores. It treats pivot heights at most $10^{-7}$ as zero and merges candidates within tolerance. Near collinearity or the radius boundary these numerical choices can lose or admit candidates. The exact theorem does not rely on those choices.

## Stability for complete data below threshold

Let $0<r<R$, $h=R-r$, $v=x-y$ in real coordinates and $d$ the circular distance between the $b$ values above. Choose any index $p$. Some $q$ has $d(p,q)≥2h$. Otherwise every $2q_i$ would lie within distance strictly less than $2h+2r=2R$ of $b_p$, violating the shortest covering arc bound.

Suppose all corresponding scores differ by at most $ε$. The square-root formula implies differences of absolute sines at most $16\sqrt2 ε$, hence differences of doubled cosines at most $64\sqrt2 ε$. For each pair the latter difference in magnitude is
$$2\sin(d(i,j))\,|\sin(v_i-v_j)|.$$
On edges with $d(i,j)≥h$ the first sine is at least $\sin h$. Concavity on $[0,4r]$ bounds the second factor below by $|v_i-v_j|\sin(4r)/(4r)$. Every vertex is at distance at least $h$ from one of the two anchors by the triangle inequality. Joining through those anchors uses at most three edges. Since $v$ is centered,
$$‖v‖_∞≤\frac{96\sqrt2\,(4r)}{\sin h\,\sin(4r)}ε.$$
This controls two admissible states using all pair scores. It gives no identical guarantee for a noisy adaptive subset.

[Lean](SquareFullReadout.lean) proves the global choice lemma and the three-edge error bound under the stated abstract hypotheses. The geometric, trigonometric and adaptive arguments are written proofs. The [tests](test_square_full_readout.py) check unique examples through 1025 lines and compare every labeled score of constructed collisions through 48 lines.

The [noisy two-reference estimate](SQUARE_GRAM_READOUT.md) controls every Gram entry without dividing by an unprotected pivot height. It also bounds the diameter of compatible centered phase configurations below threshold.
