# Which pair scores can change alone?

Take $n≥3$ unit vectors with pairwise angles strictly below $π/4$. Use the [vector payoff](SQUARE_MATCHING.md). Mark $ij$ if some other configuration in the same ambient space with **positive pairwise dot products** changes exactly that one payoff. Use one fixed baseline for all tests. Each alternative may differ. We impose the narrow diameter on the baseline only.

**The marked graph is a disjoint union of cliques.** If the baseline spans dimension $r$ and the graph has $c$ components including isolated vertices, then $n-c≤r$ and at most $r(r+1)/2$ pairs are marked. In particular every pair can change alone only if $r≥n-1$. This rank is attainable arbitrarily near alignment.

## Exact criterion

Let $U$ have the unit vectors as columns and $K=\ker U$. Group labels by the coordinate functionals $\ell_i:K→ℝ$, $\ell_i(a)=a_i$. All zero functionals make one group. Other labels share a group precisely when their functionals differ by a nonzero scalar. When $K=0$ all labels belong to the zero group.

For a pair $i,j$ let $S$ be the span of the other columns. Then $u_i∈S$ exactly when some relation $a∈K$ has $a_i≠0$ and $a_j=0$. Therefore neither endpoint belongs to $S$ exactly when the two functional kernels coincide, equivalently the labels share a group.

On positive dots the score determines the dot uniquely. If $u_i∈S$, the same linear combination of the remaining columns must represent the corresponding vector in every alternative, since the squared norm of the residual is fixed by unchanged Gram entries and equals zero. Its dot with $u_j$ is then forced. Exchange the indices for the other case.

If neither belongs to $S$, write $a,b$ for their nonzero residuals orthogonal to $S$. Choose normal $w=a$ if $a·b≠0$ and $w=a+b$ otherwise. Reflect just $u_i$ across $w^\perp$. Its change in dot with $u_j$ is
$$-2(a·w)(b·w)/‖w‖^2≠0.$$
Every other dot stays fixed. Any third label is within angle $π/4$ of both the reflected vector and $u_j$, so their angle is strictly below $π/2$ and their dot remains positive. This proves both directions and shows why positivity matters. With unrestricted signs, a payoff only determines the absolute dot.

## Dimension and sharpness

The coordinate functionals span $K^*$ since jointly they separate points. Each nonzero class contributes at most one dimension. Thus $n-r=\dim K≤c$. For component sizes $s_i$, sum $\binom{s_i}{2}$ and use $\sum_i(s_i-1)=n-c≤r$ to obtain the edge bound. A fully marked set need not be linearly independent.

In dimension $r≥2$ take $r$ columns $M\mathbf 1+e_i$ and one more $M\mathbf 1$, normalizing each. The first $r$ are independent and their sum before normalization is proportional to the last. The unique relation up to scale has no zero coefficients. All $r+1$ labels therefore share a class. As $M$ grows all baseline angles vanish. Reflected configurations also approach the same axis by comparison with an unchanged third label.

This proves an exact visibility criterion. It gives no lower bound on the magnitude of a change and does not replace the separate [noisy matching construction](SQUARE_MATCHING.md). An isolated change means the record omitting that edge is ambiguous at this baseline. Arbitrary coordinated changes can cause additional ambiguities.

The [rational implementation](square_cone.py) works on unnormalized nonzero rays. Positive column scaling preserves the classes and reflections preserve each norm. The [tests](test_square_cone.py) compare kernel classes to independent exact projections, verify the changed Gram entries, and attain the bounds in dimensions two through seven.

The [balanced two-group construction](SQUARE_RESIDUAL.md) attains the minimum rank with a payoff gap proportional to the cone radius, uniformly in the number of labels.

With [bounded incidental changes](SQUARE_PACKING.md#holding-the-signal-and-cone-fixed), the minimum dimension can fall from linear to logarithmic at the same target signal and cone radius.
