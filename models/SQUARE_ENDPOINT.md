# Linear payoff accuracy with a linear number of observations

For any fixed configuration of $n≥3$ planar lines, suppose every queried expected pair payoff has absolute error at most $ε>0$. The [estimator](square_endpoint.py) queries at most $4n-3$ distinct pairs and predicts **every** payoff within $140ε$ in exact arithmetic. The constant is conservative. No distribution or independence assumption is needed. This concerns expected scores under the common-plane law. It gives no count of individual game rounds needed to estimate them.

The [two-reference lower bound](SQUARE_GRAM_READOUT.md) depends on the policy. Its two worlds agree within noise on the queried pairs but disagree on the unmeasured pair in a tight cluster. Here extra queries within clusters recover the missing information.

## Start with two references

If $ε≥1/1600$, returning the minimum score works since the score range is $(\sqrt2-1)/8<140/1600$. Otherwise use the [regularized Gram construction](SQUARE_GRAM_READOUT.md) with $η=64\sqrt2 ε<0.057$. Retain its notation $u_i,x_i,D,p,c_i,s_i$. The doubled unit vectors are $(c_i,s_i)$, and the pivot can be oriented so $s_p≥0$.

**Separated case.** If $|u_p|≤0.95$ then $\sqrt D≥\sqrt{1-0.95^2}>0.31$. Use the approximate planar points $(u_i,x_i/\sqrt D)$. Since $|s_i|≤\sqrt D$ and $0≤D-s_p^2≤4η$,
$$|x_i/\sqrt D-s_i|≤3η/\sqrt D+|s_i|(\sqrt D-s_p)/\sqrt D≤7η/\sqrt D.$$
Each point moves by at most $(1+7/0.31)η$. Half the Euclidean distance between doubled points equals the absolute sine of their original separation. By the triangle inequality the half-distance error is at most the same point bound. Clip to $[0,1]$ and apply the score function $z↦1/2+(\sqrt2+\sqrt{1+z})/8$, whose slope is at most $1/16$. This gives error below $140ε$.

**Clustered case.** Otherwise every $|u_i|>0.95$, hence every $|c_i|>0.893>\cos(π/6)$ with unchanged sign. According to that sign, original lines lie within $π/12$ of line zero or its perpendicular, modulo $π$. For different groups the true doubled dot $G≤-1/2$. For its clipped approximation $g$, the difference of the corresponding absolute sines is
$$\frac{|g-G|}{2(\sqrt{(1-g)/2}+\sqrt{(1-G)/2})}≤12η/\sqrt3.$$
The payoff error is at most $12η/(16\sqrt3)<140ε$.

## Inside either cluster

Lift the arc to a real interval of length $π/6$. The payoff as a function of distance on this interval has derivative at least $m=\sqrt2/32$ and at most $1/16$. Clipping scores to its range and inverting gives distance estimates within $e=ε/m$.

From any group member $o$ query all distances in its group. Choose the largest estimated distance, attained at $p'$ (this is a local reference). Query distances from $p'$ to the group and use the absolute difference of two such estimates for the requested distance. Every point $x$ satisfies $|x-o|≤|p'-o|+2e$. If $p'≤o$ then $x≥p'-2e$, so $|x-p'|$ differs from $x-p'$ by a quantity in $[0,4e]$. The reflected statement holds for $p'≥o$. Subtracting two distances costs at most $4e$ from the endpoint choice and $2e$ from measurement. The payoff error is at most $6e/16<140ε$.

The two initial rows use $2n-3$ pairs. The group rows use at most twice the sum of the group sizes. Cache repeated queries, including reversed labels. Linear query order is necessary even for deterministic adaptive policies with exact inputs. On an all-coincident configuration fewer than $n-1$ edges leave a disconnected observation graph. Rotating a component by $π/2$ preserves the transcript and changes every cross-component score by the entire range.

[Lean](SquareEndpoint.lean) verifies the endpoint distance inequalities, including the final $6e$ estimate. The policy, trigonometric conditioning and query counts above are written arguments. The [tests](test_square_endpoint.py) exercise the earlier indistinguishable transcript, coincident lines, two clusters, dispersed lines and signed errors. Floating-point rounding is separate from the analytic error budget.

The [batch complexity argument](SQUARE_BATCH.md) shows that three batches suffice for this policy and gives matching upper and lower orders for one, two and three batches.
