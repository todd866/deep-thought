# How often do nine demands form a sphere?

Use the [four-phase timing game](PHASE_GRID.md#a-seven-sphere-of-compatible-timing-constraints) with tolerance 1/24 turn. Draw the four initial phases independently and uniformly on the circle, then show the start to the planner. These results depend on that distribution. They do not measure prevalence in nature.

| Compatible subsets of the nine labels | Uniform probability | Advance exemption | Late exemption |
|---|---:|---:|---:|
| All | 211843/241920 | 1 | 1 |
| All except the full set and one eight-label set | 83/672 | 8/9 | 1/9 |
| All proper subsets | 197/241920 | 1 | 1/9 |

The middle nerve is a cone. Its apex is the one label outside the missing eight-label set. The last nerve is a seven-sphere. A referee scoring only failure of all nine sees both cases together, with mass 30077/241920. Only about 0.655% of those failures have the seven-sphere.

The referee exempts one uniformly random entry independently of the start. Announce it before the planner chooses a reference and actions, and the mean win probability is 5965/6048, about 98.63%. Announce it after both have been fixed, and the mean is 242083/272160, about 88.95%. In either failing case a fixed performance can be rescued by at most one exemption and there exists a performance with exactly one miss. This explains why the late score cannot distinguish the two topologies. These are classical game values with different rules from the quantum magic square.

## Exact reduction to a volume

Let $u_i$ be the free incoming phases and $s_i=8u_i$ modulo one. The first four $s_i$ are independent uniform turns because the register update is an invertible integer map and multiplication by eight preserves uniform measure. Write

$$3s_i\equiv f_i+1+y_i\pmod 3,\qquad f_i\in\{0,1,2\},\quad 0\le y_i<1.$$

Apart from boundaries of measure zero, $f_i$ is the one forbidden scaled ternary symbol. Its circular distance exceeds 1/3 turn. The first four fractional parts $y_i$ are again independent uniform. Subtract the reference trajectory matching the first four forbidden symbols to normalize these symbols to zero. This changes no fractional parts or feasible subsets.

At each successive step take the sum of the last four fractional parts. Its integer part $c$ is in $\{0,1,2,3\}$ and the remainder is the new fractional part. The next normalized forbidden symbol is the sum of the preceding four normalized symbols plus $c$ modulo three. The four copies of the constant one minus the new one cancel modulo three. Thus each normalized forbidden tail fixes five carries modulo three. Residue zero admits both 0 and 3.

[The exact calculation](phase_volume.py) exhausts the 243 normalized tails against all 81 references. Sixteen tails prevent agreement. For each associated carry word, the nine constraints $0\le y_i\le1$ are linear slabs in four initial coordinates. Shared boundaries have zero volume. The calculation intersects every choice of four independent bounding planes, retains feasible vertices, and recursively cones each face from one vertex to its opposite facets. Each four-simplex contributes the absolute edge determinant divided by 24. Lower-dimensional pieces contribute zero. Ten failing carry words have positive volume, in pairs related by $c\mapsto3-c$.

| One carry word per reflected pair | Volume of each word | Exemptions that can rescue a plan when known in advance |
|---|---:|---:|
| 00011 | 13/96768 | 8 |
| 00110 | 1/30240 | 9 |
| 10001 | 181/483840 | 9 |
| 11122 | 1843/60480 | 8 |
| 11111 | 2153/69120 | 8 |

[Checks](test_phase_volume.py) sum the volumes of all 1,024 carry words to one and check reflection symmetry on the failing cells. A separate simulation starts from 100,000 seeded draws on a 53-bit grid and tests the reference masks directly. It found 12,229 cones among failures and 81 seven-spheres. Exact arithmetic and finite enumeration support the table. This volume computation has no Lean certificate.

## Distance to the first change

For the earlier start $(1,13,13,140)/160$, the largest open ball preserving the sphere in maximum circular distance on starting phases has radius **1/55840 turn**. The free incoming linear forms have nonnegative coefficients with sums

$$4,7,13,25,49,94,181,349,673.$$

Each forbidden symbol is constant until $24u_i$ reaches an integer. The initial distances of those nine quantities to integers in twentieths are $1,1,1,1,2,5,9,3,7$. Dividing each by 20, by 24 and by its coefficient sum gives the smallest possible input displacement to that wall. The minimum occurs at insertion eight. Subtracting 1/55840 from every initial phase reaches that wall, making all three scaled symbols permissible there. The other eight constraints still admit a common seed, so the full simplex appears. This sensitivity concerns initial phases at fixed tolerance. Relaxing the tolerance at fixed start is a different experiment.

## A single diagnostic after failure

At tolerance 1/24 the one exceptional insertion is always **number 3**. First test whether all nine demands can be met. If they cannot, repeat the optimization from the same start with only the third demand waived. A pass identifies the seven-sphere. A second failure identifies the cone. A waiver at any other position always allows success. This diagnostic presupposes exact feasibility checks. A player's unsuccessful attempt need not establish infeasibility.

The [finite check](test_phase_volume.py) includes all 243 normalized tails, even ones of zero volume. Of the 16 failing tails, four permit all nine omissions. For each of the remaining twelve, only omitting entry 3 fails. An omniscient planner may reselect the entire sequence on each test. At a rounding boundary all three symbols are allowed at the affected entry. Arbitrarily forbid one there. If the original nine demands fail, this harder version fails too, so every omission except possibly the third works for the harder version and hence for the original. This also proves the classification for exact boundary starts. A rational cone example with entry 3 on a boundary is (1,2,29,1)/32.

Consequently, after a known failure only one further yes/no feasibility answer is necessary and sufficient to distinguish the two nerves in the worst case. Both types occur with positive volume, so the original failure alone leaves the type ambiguous. The conclusion uses the specified order of the additive register, action grid and tolerance.

[Changing resolution](PHASE_CUTOFFS.md) gives sharp upper thresholds for the sphere and for any failure, including a counterexample to the diagnostic at tighter tolerances.
