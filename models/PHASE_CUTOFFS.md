# When can every start follow a nine-entry phrase?

Keep the [nine insertion demands](PHASE_GRID.md#the-earliest-impossible-phrase) and offer $N\ge1$ equally spaced pulses per step. The planner knows the initial four phases and can select one free trajectory on thirds. Write $b$ for the maximum allowed error in turns and $B=Nb$ for its scaled value. These bounds concern nine insertions only.

| Menu | Smallest $b$ guaranteeing all nine from every start | Can the nerve be a seven-sphere? |
|---|---:|---|
| $3\nmid N$ | $11/(24N)$ | Exactly when $13/(42N)\le b<5/(14N)$ |
| $3\mid N$ | $1/(2N)$ | Never |

For $3\nmid N$ and $B\ge1/3$ the possibilities are exact.

| Scaled tolerance | Possible nerves |
|---|---|
| $1/3\le B<5/14$ | Simplex, cone missing one facet and the full face, seven-sphere |
| $5/14\le B<11/24$ | Simplex or that cone |
| $11/24\le B$ | Simplex only |

On this range, after a failure, reoptimizing without entry 3 separates the sphere from the cone. Below $1/3$ the rule can fail. The table makes no classification of all smaller tolerances.

Increasing the menu from eight to nine values improves the worst error from $11/192$ to $1/18$ turn. At fourteen to fifteen values it worsens from $11/336$ to $1/30$. Replacing a grid can remove old actions. Every pair of successive grid sizes $N,N+1$ with $3\mid(N+1)$ has this reversal for $N>11$, with equality at 11.

## Reduction and the exceptional entry

Let $s_i=Nu_i$ modulo one for the free incoming phases $u_i$. A scaled reference stream $a_i/3$ gives optimal scaled errors $\|s_i-a_i/3\|$ simultaneously by nearest lifts. If $3\mid N$, every scaled reference is zero. Individual feasibility then implies joint feasibility, and the first scaled phase can equal a half turn. Otherwise multiplication by $N$ permutes the ternary symbols. Every scaled reference still occurs, and every scaled start occurs. All [uniform-start probabilities](PHASE_VOLUME.md) therefore transfer at $B=1/3$.

For $B\ge1/3$ there is at most one forbidden symbol per entry. Fill any blank with one artificial prohibition. An infeasible instance stays infeasible. Subtracting the ternary trajectory beginning with the first four prohibitions leaves four zeros and a five-symbol tail. The [finite classification](test_phase_volume.py) gives 16 failing tails. For every one, omitting any entry except possibly 3 permits a plan. Removing artificial prohibitions preserves those plans. Thus on failure, entries 1, 2, 4 through 9 must each have a genuine prohibition. The cone misses exactly the face omitting 3 and the full face. In the sphere case every entry has a genuine prohibition.

## A short relation bounds every failure

Use weights $w=(-1,0,0,-1,0,-3,-2,0,1)$. The sum recurrence gives $w\cdot s=0$ modulo one. For every failing normalized forbidden stream $f$, the [finite relation check](test_phase_cutoffs.py) gives $w\cdot f\ne0$ modulo three. This also holds before normalization because $w$ annihilates the subtracted trajectory.

All nonzero weights are on genuine prohibitions. Thus on the support of $w$, the scaled phase is strictly within $1/2-B$ of $f_i/3+1/2$ on the circle. The weights sum to an even integer and their absolute sum is eight. By the triangle inequality,

$$1/3=\|w\cdot(f/3+1/2)\|<8(1/2-B).$$

Consequently every failure has $B<11/24$. For $B\ge1/2$ feasibility is immediate.

## A stricter bound for the sphere

A sphere requires a nonempty proper set of allowed symbols at each entry. An empty set would kill a singleton face, and an unrestricted entry could be added back without cost. For the first four entries, translate the distinguished symbol (the sole allowed or sole forbidden one) to zero by subtracting a trajectory. This leaves two choices of set at each of those four positions and six at each later one. The [independent mask search](test_phase_cutoffs.py) covers all $2^4\,6^5=124416$ patterns. It tracks the surviving seeds and those that survive when each earlier label is omitted. Once any omission has no survivor, later demands cannot repair it. Exactly four normalized patterns fail only on the full set. Every one permits **two symbols per entry**, with the same four forbidden tails as before.

Use the [fractional parts and carries](PHASE_VOLUME.md#exact-reduction-to-a-volume) of $3s_i$. Write $t=3B-1$. A genuine prohibition requires $t<y_i<1-t$. Admitting both remaining symbols also requires $1-3B\le y_i\le 3B$, since their scaled distances are $y_i/3$ and $(1-y_i)/3$. Put $r=\min_i\min(y_i,1-y_i)$. Then $r>t$ and $r\ge1-3B$. The five integer carries satisfy $c_j=\sum_{i=j}^{j+3}y_i-y_{j+4}$ and adjacent carries differ by $2y_{j+4}-y_j-y_{j+5}$, strictly between $-2$ and $2$. The four sphere tails give just two remaining carry patterns up to reflection $y\mapsto1-y$, $c\mapsto3-c$. The [check](test_phase_cutoffs.py) enumerates those patterns and verifies these identities by substitution.

* For 00110, $6=8y_9-4y_1-6y_2-7y_3-15y_8\le8-40r$, so $r\le1/20$.
* For 10001, $0=2y_2+3y_3+4y_4+4y_5-y_8\ge14r-1$, so $r\le1/14$.

Hence every sphere requires $13/42\le B<5/14$. The second witness below works throughout that interval.

## Witnesses and the lower limit of the diagnostic

Divide the following scaled initial words by $N$ for the physical start, with $3\nmid N$. Costs are the smallest attainable scaled maximum errors, computed by checking all 81 seeds.

| Scaled start | All nine | Omission results |
|---|---:|---|
| $(11,12,9,3)/24$ | 11/24 | Omitting 3 still costs 11/24. Every other omission costs at most 1/4. |
| $(37,15,15,1)/42$ | 5/14 | Each omission costs 13/42. |
| $(0,0,1,1)/2$ | 1/3 | Omitting 1 costs 1/6. Every other omission costs 1/3. |

The zero start supplies the simplex. The last row breaks the two-type classification arbitrarily close below $1/3$. In particular, a failed test without entry 3 no longer implies every other waiver works. These are analytical bounds with exact Python checks of the finite cases.

[The signed count](PHASE_SIGN.md) explains the third-entry diagnostic and compares three reversible systems that agree on the whole ternary code.
