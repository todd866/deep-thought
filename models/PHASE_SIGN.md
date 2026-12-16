# Same ternary dynamics, three different feasibility tests

Take four phases on the circle. Each step shifts left and appends the dot product of the old state with an integer row, plus a pulse. The rows below have first coefficient one, so the previous state can be recovered from the new state and the pulse. They are congruent modulo three. From **every** initial word of thirds, all three unforced dynamics agree forever. The same holds under common pulses in thirds.

For any $N$ coprime to three, use pulses in multiples of $1/N$ and the same initial word $(0,0,2,6)/(7N)$. The planner must track one autonomous trajectory on thirds to within $1/(3N)$ turn on selected insertions among the next nine. The [nearest-lift argument](PHASE_GRID.md#the-earliest-impossible-phrase) works for every integer row because all earlier pulses contribute an integer multiple of $1/N$ to the incoming phase.

| Row | Free incoming phases multiplied by $N$, in sevenths | Infeasible sets of demands | Nerve |
|---|---|---|---|
| $(1,1,1,1)$ | 1 2 4 6 6 4 6 1 3 | All nine, and all except 3 | Cone |
| $(1,1,-2,1)$ | 2 6 3 6 1 5 5 2 5 | All nine only | Seven-sphere |
| $(1,1,1,-2)$ | 4 0 5 0 2 1 5 0 1 | None | Filled simplex |

The [physical replay](test_phase_sign.py) tries all 81 seeds, minimizing over physical pulse choices at every insertion, and checks all 512 demand sets for four menu sizes. Scaling proves the extension to every coprime size. For one such fixed menu, first test the full set. If it fails, waive entry 3 and reoptimize. These two binary tests distinguish the three rows under that three-way promise. A calibrated measurement of the first free incoming phase also distinguishes them in one observation. Any number of perfect observations confined to unforced thirds fails to distinguish them.

The three dynamical systems have the same underlying four-torus. Their actions on its first homology differ in the displayed coordinate basis. In fact the companion matrices have different characteristic polynomials, so a topological conjugacy would induce an impossible similarity on first homology. The finite code sees only the reduction modulo three. This is a concrete gap between verifying the entire code and identifying its continuous dynamics.

## Why the third entry is exceptional

There is a short obstruction test over the field of three elements. Let $L_i(x)$ be the nine linear outputs from a four-symbol seed $x$. At scaled tolerance at least a third, each demand forbids at most one field symbol $f_i$. When none is forbidden, invent one to make the test harder. For omission $j$ consider the signed sum

$$C_j(f)=\sum_{x\in\mathbb F_3^4}\prod_{i\ne j}(L_i(x)-f_i).$$

A nonzero sum forces at least one seed avoiding all eight prohibitions. More usefully, **the sum is independent of the prohibitions**. Summing a monomial over the four coordinates gives zero unless each exponent is positive and even. In degree at most eight the sole surviving exponent vector is $(2,2,2,2)$. Each coordinate contributes $-1$, so the sum is exactly that coefficient and only the leading product contributes. The argument works for $2k$ linear demands in $k$ ternary variables, with sign $(-1)^k$.

Set all prohibitions to zero. The [field calculation](phase_sign.py) for the sum rule gives

$$C=(2,2,0,2,2,1,2,2,2).$$

Thus every omission except possibly 3 restores feasibility, whatever the prohibitions. The cone in the table proves the exception is real. Running the sum recurrence backward uses row $(1,-1,-1,-1)$ and reverses the nine-entry code, so the zero moves to position 7. This reversal concerns the order of the constraints. It does not establish an irreversible arrow of time.

## When the test is inconclusive

There are 18 ternary rows with nonzero first entry and coefficient sum one modulo three, precisely the invertible shifts fixing every constant ternary word. [Enumeration](test_phase_sign.py) checks all 243 normalized forbidden tails for each. In 17 rules the zero positions exactly match the positions where some choice of prohibitions defeats even the eight surviving demands. For $(2,2,1,2)$ the sum vanishes at both endpoints, yet every single omission always works. All eight failing normalized patterns for that rule are spheres. Cancellation can hide successful strategies. This comparison treats prohibitions as arbitrary inputs. Particular continuous dynamics can restrict which patterns occur.

[Active diagnosis](PHASE_PROBE.md) starts from zero and gives exact precision requirements for distinguishing these rules with a finite pulse menu.

[PhaseCode](PhaseCode.lean) proves agreement for additive maps differing by a multiple of q on states killed by q, including adaptive controllers whose pulses preserve that condition. It also checks a one-step separation criterion and the inverse of the shift. [PhaseNerve](PhaseNerve.lean) checks the three finite classifications above and the original seven-sphere example. It enumerates ternary references and records which singleton failures are possible, with zero-based indices. The geometric interpretation and homology argument are analytical.
