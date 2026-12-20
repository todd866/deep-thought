# When update order changes the winding

Three signed phase increments (z,x,y) start at (1/3,1/3,1/3) turns.
Their compliances are (c,1,1), with c ≥ 1. Write r = c/(1+c).
Left and right redistribute the sum of z and one neighbour in proportions
r and 1−r. Base averages x and y. Parallel averages the two candidate
states computed by left and right from the same input.

[SlipSchedule.lean](SlipSchedule.lean) proves that each move preserves
the sum and never increases (1−r)z²+r(x²+y²). The invariant confines
x and y to [2(1−r)/3,1/3]. Hence z stays below or at r(1+2r)/3,
and left then right attains the bound. For parallel alone, z evolves by
z ↦ r(1+z)/2 and converges to r/(2−r).

| Strict passage above half a turn | Lean criterion | Equivalent compliance |
|---|---|---|
| Some finite schedule | 2r(1+2r)>3 | c>(2+√13)/3 |
| Parallel alone | r>2/3 | c>2 |

For c=19/10 the two sequential moves give z=1273/2523 > 1/2.
Parallel tends to 19/39 from below. At c=2 parallel never reaches
the threshold in finite steps.

## A lasting record of the first two moves

After each update, subtract one turn from z if it exceeds 1/2. Keep
the positive representative at equality. Before the first crossing,
the band bounds imply 1/3 ≤ z < 1 and 0 < x,y ≤ 1/3. Thus z is the
only coordinate needing correction. The sum of the representatives
is the winding of a piecewise shortest-arc ring with this tie convention.

Lean proves the following for the discrete model.

- `wrapDescent` shows that even the corrected update cannot raise energy.
- `release` puts the ring in the zero-sum sector with all magnitudes
  strictly below half. There each pair sums to the negative of the
  remaining increment. Splitting that sum or averaging two proposals
  keeps all three strictly inside the interval. Hence `trapped` holds
  for every finite continuation, including schedules that never mix.
- `dichotomy` and `exactThreshold` classify reachable sectors and give
  the same sharp threshold for reaching zero as for unwrapped passage.
- `memory` compares left then right with two parallel updates. For
  (2+√13)/3 < c ≤ 2, after any common number of further parallel
  updates their windings are respectively zero and one. With c > 3
  the left update alone already slips, a separate case of `slipPersists`.

The uniform start has excess energy relative to the relaxed state
in [Weak link](WEAK_LINK.md). The conversion from r to c and geometric
interpretation are paper deductions.

## How much disturbance can the record tolerate?

After the two clean write moves, use parallel updates. Add a disturbance
(dz,dx,dy) to each proposal with sum zero and each absolute value at most
ε ≥ 0 turns. Independent choices at every step are allowed. Safety means
that every finite prefix stays strictly within half a turn on every link,
preserving the original sum without needing a correction.

For the writing range above, Lean's `memoryRadius` proves that both records
are safe for every such sequence exactly when

    ε ≤ (2−3r)/4 = (2−c)/(4(1+c)).

For winding m, the weak link evolves by z' = r(m+z)/2 + dz. At m=1,
z=1/2, the unused space before adding dz is exactly the displayed margin.
The other two links also stay inside since each unperturbed magnitude is
strictly below ((1−r)+1/2)/2. For r ≥ 3/5 this leaves at least the same
margin. At m=0 the weak link has more room too.

For the constant disturbance (ε,−ε/2,−ε/2) starting from winding one:

- At equality, `criticalGap` and `vanishingGap` show that the positive
  distance to the boundary is multiplied by r/2 each step and tends to
  zero. Finite survival gives no uniform separation from the boundary.
- Above the margin, `biasCrosses` proves the unwrapped z exceeds half
  in finite steps. Thus the strict safety guarantee fails. This is a
  worst-case statement, not a claim that every larger disturbance erases memory.

At c=19/10 the radius is 1/116 turn. Exact rational tests at 1/115
confirm that the specified bias first crosses on step five after writing,
and wrapping then gives winding zero. At c=2 the radius is zero despite
indefinite noiseless retention. Increasing compliance within this range
makes the sequential crossing deeper while reducing tolerance to noise.

## Writing and retaining under the same noise budget

Now apply the same kick rule after **every** move, including the first two.
A successful zero write stays inside on the left move, crosses strictly
on the right move and remains inside after wrapping and on every subsequent
parallel step. The one path uses parallel moves throughout and must stay
inside from the start. The protocol requires a definite write on schedule,
so an exact half-turn tie fails.

For first and second kicks d and f, the second weak increment before
wrapping equals

    r(1+2r)/3 − r d.x + f.z.

Both kicks can be (−ε,+ε,0). Thus the write loses up to (1+r)ε, with
equality possible. The same disturbance twice is enough. The side-link
bounds and first-step safety are checked in Lean by `writeBounds`.

For 3/5 ≤ r ≤ 2/3, `reliableIff` gives the two simultaneous requirements

    ε ≤ (2−3r)/4
    (1+r)ε < r(1+2r)/3 − 1/2.

Outside this interval `necessaryRange` excludes reliable designs for
the whole family c ≥ 1. For a fixed budget the largest r permitted by
retention is (2−4ε)/3. This choice maximises the write margin among
admissible designs. Substitution yields the exact existence criterion
in `optimalBudget` for ε ≥ 0,

    ε < (89−3√865)/136 ≈ 0.00564230 turns per link per update.

This is a supremum. At the boundary a worst-case write ties.

| Compliance c | Guaranteed budget under the stated protocol |
|---|---|
| 19/10 | Every ε strictly below 23/8352 ≈ 0.002754 |
| 176/91 | Up to and including 1/178 ≈ 0.005618 |
| Any c ≥ 1 | None can guarantee 1/177 |

The tuned example is the exact Lean theorem `tunedExample`. A 1.79%
compliance increase more than doubles the end-to-end tolerance while
reducing the retention-only margin. This is specific to the two specified
write sequences, parallel maintenance, strict branch convention and
zero-sum disturbances. It establishes no thermal law or biological mechanism.

Run `sh atlas/check-slip-schedule.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.

## What changes if compliance follows a shared schedule?

Use coefficient p on the first update, q on the second, then s on all
parallel storage updates. The sequence of coefficients is fixed before
the bit is known. Only the move choices distinguish the two write paths.
The disturbances and strict requirements are unchanged. The proof
quantifies over all kicks on both paths, so their actual noise histories
need not coincide.

[SlipSchedule.lean](SlipSchedule.lean) proves in `shapedBudget` that some
such schedule exists with p,q,s in [1/2,1) exactly when

    0 ≤ ε < (31−√913)/48 ≈ 0.01633563 turns.

This is about 2.90 times the fixed-coefficient supremum. The improvement
uses extra control. The model charges no cost for changing compliance
and makes no energy comparison between different settings.

### Why the first move matters

Both paths have the **same first weak increment** 2p/3 before noise.
Yet the sequential path leaves a smaller x than the parallel path.
The second update converts this hidden difference into a change of winding.
The three necessary inequalities are

    2p/3 + ε < 1/2
    q((1+2p)/3 − ε) − ε > 1/2
    q(1+2p/3 + ε)/2 + ε < 1/2.

The first prevents a premature crossing. The others force the two
worst-case proposals onto opposite sides. Eliminating p and q gives
ε < 1/6 and D = 1 − 62ε + 48ε² > 0. For sufficiency the proof chooses
p = 3/4 − 3ε/2 − D/100, q = (2−4ε)/3 and s = 3/5.
It also checks both side links and every finite storage continuation.

### Exact example

`shapedExample` uses p = 29/40, q = 20/31 and s = 3/5. The corresponding
compliance ratios are 29/11, 20/11 and 3/2. At ε = 1/62 the [fraction
tests](test_slip_shaped.py) check all 36 pairs of extreme disturbances.
The smallest sequential second proposal is 2885/5766. The largest
parallel one is 1441/2883. They clear half a turn by 1/2883 and 1/5766
respectively. At ε = 1/61, D is negative, excluding every schedule in
this family. The result concerns this discrete three-link protocol.

### A common probe distinguishes two hidden states

In a separate experiment, only the first move differs. Use the same
coefficients as above and reduce the budget to 1/100. Compare left with
parallel on the first step, with a shared kick d. Both histories have
winding one and exactly the same z reading. The parallel state's x exceeds
the other's by 3/40 turn. The first reading alone cannot identify the path.

Now apply **right to both** with a shared kick f. Lean's `commonRead`
proves that the first path has winding zero after wrapping and the second
has winding one. Both keep their respective winding under all subsequent
admissible parallel traces. The first move leaves a distinction in x that
the common interaction converts to a stable record. This establishes
observational ambiguity for z alone. It does not require that the entire
configuration be unobservable. The 1/62 result uses different second moves
and does not apply to this common probe.
