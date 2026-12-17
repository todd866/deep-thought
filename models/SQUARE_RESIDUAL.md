# Isolated pair changes with a uniform score gap

For every $n≥3$ and $0<ρ≤1/8$ there is a single baseline of rank $n-1$ with every direction within $ρ$ radians of a common axis. For **each** chosen pair an alternative in the same space changes just its [expected payoff](SQUARE_MATCHING.md) by at least $ρ/96$. All alternate directions stay within $3ρ$ of the original axis. The bound is independent of $n$, and it shrinks with the cone. The [kernel criterion](SQUARE_CONE.md) shows that the rank requirement is sharp among positive-dot alternatives.

## Two groups

Split the labels into groups of sizes $a=⌊n/2⌋$ and $b=n-a$. Let $h$ be a unit vector orthogonal to the label coordinates. Within group $G$, set
$$p_i=e_i-|G|^{-1}\sum_{k∈G}e_k,\qquad v_i=h+ρp_i,\qquad u_i=v_i/L_i,\qquad L_i=‖v_i‖.$$
Group averages of the unnormalized vectors give $h$, and the centered groups have orthogonal spans of dimensions $a-1,b-1$. Thus the total rank is $n-1$ even though the convenient coordinate representation uses $n+1$ slots. We have $1≤L_i≤\sqrt{1+ρ^2}$ and angle to $h$ at most $\arctan ρ≤ρ$.

Within a group replace $u_i$ by $u_j$. Every other dot stays fixed by symmetry. The changed dot increases by $ρ^2/L_i^2$.

Across groups take $i$ in the first and $j$ in the second. Reflect only $u_i$ in the hyperplane normal to
$$w=ρh+a p_i+b p_j,\qquad D=‖w‖^2=ρ^2+a(a-1)+b(b-1).$$
Indeed $w·v_k=ρa$ for $k=i$, $ρb$ for $k=j$, and zero otherwise, by the group centering formula. This includes $n=3$, where $p_i=0$ for the singleton but $w·v_i=ρ$ still holds. The dot decreases by
$$\frac{2ρ^2ab}{D L_i L_j}≥\frac{ρ^2}{1+ρ^2}≥\frac{64}{65}ρ^2,$$
since $D-2ab=ρ^2+(a-b)^2-n≤0$. Reflection stays inside the original span. A third vector is unchanged and remains within $2ρ$ of the altered vector. Hence the latter is within $3ρ$ of $h$, and the changed pair is separated by at most $4ρ$.

## From dot gap to payoff gap

Write $x,y$ for the two values of the changed dot and $s,t$ for the sines of the corresponding angles. Then $x+y≥7/4$ by $\cos θ≥1-θ^2/2$ and $θ≤1/2$, while $s+t≤6ρ$. For the absolute payoff gap $g$,
$$ |x-y|(x+y)=8g(\sqrt{1+s}+\sqrt{1+t})(s+t)≤144ρg.$$
The dot lower bound gives $g≥ρ/96$. Conversely the score as a function of angle has slope magnitude at most $1/16$, hence $g≤ρ/4$. Thus the scaling in cone size is sharp up to constants.

For simultaneous score tolerance $δ≤1/2304$ choose $ρ=288δ$. Each isolated change is at least $3δ$, so bounded scoreboard errors of size $δ$ leave disjoint intervals on the changed pair. Every other pair has identical expected scores. Detectability here presumes access to the changed pair and enough trials to achieve the desired precision.

## Feedback lower bound at the minimum rank

The [matching argument](SQUARE_MATCHING.md#charging-all-possible-additions) also works in this space. Restrict matchings to the larger group. For each matched pair copy one member onto the other. Distinct source vectors in that group have the same mutual dot, and cross-group dots never change. Every matching therefore alters only the marked scores from the baseline, with a common decrease in $[3δ,72δ]$. The alternatives have rank at most $n-1$ and remain within $ρ$ of $h$.

There are $b≥n/2$ eligible labels, so the same deletion argument gives order $n^2\log(n)/δ^2$ worst-case expected independent trials even with unlimited feedback. The likelihood bound uses $81(72δ)^2$ per affected trial. Direct averaging gives the matching upper order. This applies to the abstract vector game, with no conclusion about qubit hardware.

[Lean](SquareResidual.lean) verifies the balanced-size inequality, normalized dot margin and scalar conversion to a payoff margin. The geometric realization and statistical reduction are written proofs. The [implementation](square_residual.py) uses rational rays. [Tests](test_square_residual.py) check every pair for sizes three through ten at radii $1/8$ and $10^{-12}$. Norms, unchanged dots and the squared dot margin are checked exactly. The final payoff calculation uses floating-point square roots.
