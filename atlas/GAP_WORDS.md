# How much state does a programmable clock need?

[Lean](GapWords.lean) · [Fixed oscillator return times](PULSE_DEADLINE.md)

A machine uses one fixed update and a binary detector. Vary only the
initial state. Require it to realise every sequence of gaps of one or
two steps summing to m, with registrations at steps 0 and m. There is
no further input, external phase label, or time-dependent decoder.
Different horizons can use different machines.

## Exact minimum for m ≥ 2

With F₀ = 0 and F₁ = 1, the required number of states is the Lucas
number Lₘ = Fₘ₊₁ + Fₘ₋₁. Requiring reversible dynamics costs no
additional states for this particular task.

| Steps | Minimum states | Necessary fixed-rate phase count at tolerance 0.1 turn |
| ---: | ---: | ---: |
| 10 | 123 | 3 |
| 20 | 15,127 | 5 |
| 50 | 28,143,753,123 | 11 |
| 100 | 792,070,839,848,372,253,127 | 21 |

Encode gaps as 1 and 10, omitting the final common registration. The
number of m-bit words obeys the Fibonacci recursion by splitting on
the first gap. These distinct futures require Fₘ₊₁ registering starts.
For words beginning with 10, advancing one step gives a silent state
whose next m readings are 0, the remaining word, and the final 1.
There are Fₘ₋₁ distinct such futures. They cannot share a state with
a registering start. This reasoning needs only determinism.

For equality take both sets of words as states, rotate one position
and read the leading bit. Rotation is a permutation of this pool.
These are indexed circular words, with different rotations counted
when they give different readings. The construction repeats after m
steps. It encodes the chosen program in the initial state.

## From states to dimensions

Assume each witnessed event sample stays an event under any perturbation
of distance strictly less than ε. No such margin is required of the silent
samples. Any partition whose cells keep trajectories closer than ε
through the first m samples needs at least Lₘ cells. For nonexpanding
dynamics it suffices that the initial diameters are strictly below ε.
A fixed compact nonexpanding system therefore has a finite horizon for
this task at any fixed positive tolerance.

For d phases translated by a fixed vector each tick, measure distance by
the largest circular displacement in turns. Divide each circle into q
half-open arcs. At ε = 1/q, q ≥ 2, the Lean theorem `torus` yields

    Fₘ₊₁ + Fₘ₋₁ ≤ qᵈ.

This necessary dimension bound need not be sufficient. It does not cover
changing frequencies, expanding dynamics, fresh inputs or unspecified
sensory precision. Reversibility alone does not imply nonexpansion.
A very long single recurrence can arise from a single slow mode. Here
the observable evidence is a whole family of reproducible schedules.

Run `atlas/check-gap-words.sh` for the 12-statement audit.
