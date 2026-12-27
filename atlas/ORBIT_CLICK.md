# What does one unused choice cost?

A register displays zero on every lap. Imagine a button that advances
the register by one place and lets the same program resume. Press it
once, on any lap you choose, or leave it alone forever.

**Even on runs where nobody presses the button, the machine must be
ready to answer a question about an input it may never visit.**

For eight possible readings, replay alone takes 109,600 states. A
single reversible click raises the minimum to 289,832, about 90% of
the 322,560 needed for unrestricted reuse. These are numbers of
distinguishable configurations. The ratios do not measure bits or heat.

| Readings | Replay | One click allowing mergers | One reversible click | Repeated dial |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 15 | 18 | 18 | 18 |
| 4 | 64 | 92 | 92 | 96 |
| 5 | 325 | 550 | 560 | 600 |
| 6 | 1,956 | 3,822 | 3,978 | 4,320 |
| 7 | 13,699 | 30,380 | 32,116 | 35,280 |
| 8 | 109,600 | 272,008 | 289,832 | 322,560 |

## What the observer can do

Prepare any permutation p of k values and any starting value x. A
fixed machine must display x, p(x), p²(x), … at successive lap
boundaries. A click after n laps changes the reading y = pⁿ(x) to
(y + 1) mod k. Thereafter the same p must act forever. The observer
sees only the current register value. The program is supplied once,
at preparation. The protocol places no condition on a second click
and charges nothing for enforcing the one-click limit.

One click can still miss part of the program. With four values,
compare the identity with a swap of 2 and 3. Start at 0. Whether
we wait or click once, the two programs agree forever. Two clicks
can reach 2, where the next lap distinguishes them.

## Why reversibility costs extra

Write a passive future as a cycle with its current reading first.
For example, (0,1) and (1,0) describe alternating readings at
different phases. A **profile** specifies the passive future and,
at each position on it, the future that would follow a click.
If two profiles differ, some permitted sequence of readings
distinguishes them. They must start in distinct states.

Group states into rows by passive future a. Write C(a) for the
number of profiles starting in row a and D(a) for the number of
profiles whose immediate click lands in row a.

* If a click may merge states, one state per profile suffices.
  Advancing a lap rotates the profile. A click can choose any
  profile with the required passive future.
* An injective click needs D(a) distinct destinations in row a.
  An injective lap must carry them all to the next rotation, and
  eventually around the entire cycle. Every rotation therefore
  needs room for the largest incoming count on that cycle.

The exact minimum for reversible laps and clicks is

$$
\sum_a \max\left\{ C(a), \max_{b\text{ a rotation of }a} D(b) \right\}.
$$

The two demands can use the same states. Add just enough spare states
to each row to meet the larger demand. The number of profiles is
constant around each rotation cycle, so the spares can rotate in step.
Assign distinct destinations within each target row to all required
clicks. Pair the remaining inputs and outputs arbitrarily to obtain a
permutation. This attains the bound.

With five values, the constant-zero row has 16 profiles but 18
incoming clicks. Two spare states for each constant row account for
the whole increase from 550 to 560. With six values, 18 clicks arrive
at (0,1) and 16 at (1,0). A reversible lap forces both rows to hold
at least 18. Across all rows, ignoring rotation would give 3,966
states, twelve short of the minimum.

## Counting without generating all permutations

For a fixed cycle with support S, each click reaching outside S
reveals another cycle. Among the q remaining labels, mark the r
labels in (S + 1) ∖ S, with addition modulo k. Every additional
visible cycle must contain at least one marked label. Write F(q,r)
for the number of possible collections of such cycles. F(q,0) = 1.
For r positive,

$$
F(q,r)=\sum_{j=0}^{q-r}\binom{q-r}{j}r(r+j-1)!.
$$

Choose j extra labels. Permute the r marked labels, then insert
the chosen extras in a fixed order after an existing label. There
are r choices of insertion point, then r+1, and so on. Removing
the extras in reverse order recovers the choices. This gives C(a).

For D(a), let y start the target cycle and u = y−1 modulo k. If u
belongs to S, the source is the same cycle starting at u, giving
D(a) = C(a). Otherwise sum over possible source supports T disjoint
from S and containing u. Each contributes

$$
(|T|-1)!\, F(k-|S|-|T|,\ |(T+1)\setminus(S\cup T)|).
$$

The factorial orders the source cycle starting at u. The target
cycle is fixed. Only the successors outside both supports still
need accounting. The peak over starting points is independent of
the ordering within S, so each support contributes |S|! times its
per-row maximum to the reversible total.

## Scope and checks

[OneClick.lean](OneClick.lean) proves the general lower bounds and
constructions. [OrbitClick.lean](OrbitClick.lean) proves they apply
when only scalar readings are available, for any fixed intervention
map on a nonempty finite register. The table uses the forward dial.
The numerical counts and subset formula are separate calculations.

[The earlier replay and reuse result](ORBIT_MACHINE.md) includes a
clock. Here each step is one full lap. Multiplying by L is justified
if the same observable primitive L-phase clock stays in phase through
every permitted click. Then distinct phases have distinct future
clock readings, reversible ticks carry the boundary states through
all L phases, and adjoining a phase counter attains the product.
This clock extension is a separate argument.

Run the two Lean checks, print the counts, and compare the subset
calculation with explicit machines through seven values. The tests
also check scalar readings for every program through five values.

```sh
sh atlas/check-one-click.sh
sh atlas/check-orbit-click.sh
python3 -B -m atlas.orbit_click
sh atlas/check-tests.sh -p 'test_orbit_click.py'
```
