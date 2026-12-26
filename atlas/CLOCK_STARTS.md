# How often can a clock be ready without resetting it?

Fix a deterministic evolution F and a single natural-valued display C. Call x a
successful start if the readings from x through F^N x agree with ages 0 through N
to within e ticks at every step. The observer cannot subtract a saved initial
reading or reset the device when sampling x. A clock given such a reference is
answering a different question.

Write w = 2e + 1 and L = N + w. For N ≥ w, at most w of any L consecutive
positions on any orbit can be successful starts. Under an invariant probability
law with measurable success event A this gives

    p = P(A) ≤ w/L.

For N < w the constant display e succeeds everywhere. For 1,000 transitions,
the sharp bound is 1/1,001 with exact readings and 1/201 with two ticks of error.

## Why the bound is sharp

Two starts separated by w through N steps would demand incompatible readings at
the second start. Relative to the earliest start in an L-window, the remaining
offsets must lie in [0,w) or (N,N+w). Subtract N from the latter. No collision
is possible since that would require a forbidden separation of N. This packs all
starts into w slots. Averaging the count under stationarity proves the bound.

On a reversible cycle of length L, advance one position and display max(0,z-e)
at position z numbered from zero. Exactly positions 0 through w−1 succeed.
Under uniform sampling each position has weight 1/L, giving equality. Lean
checks bijectivity and the exact set of starts. The uniform weighting here is
the elementary counting step.

## What the clock reveals about the dynamics

Let H be the zero-one success indicator. Sliding the window by one changes its
count by H(F^L x) − H(x). The absolute change is bounded by the sum of the two
windows' deficits below w. Taking expectations gives

    P(H(x) ≠ H(F^L x)) ≤ 2(w − Lp).

At equality in the frequency bound, H repeats after L steps almost surely.
Stationarity extends this to every forward shift by a countable intersection.
The full state may still carry arbitrary hidden motion. For instance, taking a
product with an irrational circle rotation leaves the display unchanged and
removes full-state recurrence at any exact positive integer period.

A further consequence, now checked in [Clock memory](CLOCK_MEMORY.md), is that a mixing invariant law cannot attain
the bound. At saturation, the joint probability of success now and after kL
steps equals p for every positive k. Mixing would force its limit to be p²,
impossible for 0 < p < 1. This argument gives no uniform gap over mixing laws.

## Scope and checks

The step index already supplies an order of change. The proof constrains the
availability of an internal age reference under stationary sampling. It does
not derive physical time, thermodynamic cost, or an arrow from reversibility.
The bound does not require invertibility. The attaining example has it.

See ClockStarts.lean for the 13 results through the almost-sure single-shift
identity, cycle construction and short horizon. The product example is a paper argument. ClockMemory.lean proves the
mixing obstruction and a quantitative bound for consecutive returns. Run atlas/check-clock-starts.sh and
python3 -B -m unittest atlas/test_clock_starts.py from the repository root.

[Clock tower](CLOCK_TOWER.md) classifies all boundary updates for finite reversible clocks at the exact uniform bound.

[Clock clusters](CLOCK_CLUSTER.md) classifies optimal start patterns with tolerance and proves the sharp change at N = 2e+1.

[A clock sharing storage with a repair mechanism](REPAIR_CLOCK.md)
distinguishes sampling a uniformly chosen configuration from sampling
along the clean clock orbit. The two can give very different chances
of finding the register ready.

[Starting after a mismatch](REPAIR_ENTRY.md) gives another stationary
bound. A start that guarantees N future clean readings after a mismatch
can occur at most once in any N+2 consecutive positions, even when
several internal states qualify as ready.

[Access from an arbitrary configuration](REPAIR_ACCESS.md) gives
sharp waiting bounds under uniform sampling. It also quantifies what
changes if the observer supplies a reference by retaining the initial
phase, the alternative described at the start of this note.

[Auditing a clock by intervention](REPAIR_PROBES.md) asks how an
observer could verify readiness. In a family of single-cycle devices
every repair response can vary independently under the same passive
flag and phase record.

[An internal observer](REPAIR_OBSERVER.md) schedules those interventions
using the flag as its clock. It costs one extra controller state to
distinguish the completed test from the prepared start in a snapshot.
