# How long can a hidden phase difference stay invisible?

On every odd ring of at least three sites, two initial states can have
the same winding and identical circular readings at every site from
step 0 through any prescribed step n, then disagree at step n+1.
The cost in hidden phase difference is exact.

| Last matching step | First disagreement | Minimum peak edge discrepancy in full turns |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 3 | 4 | 8 |
| 10 | 11 | 1,024 |
| 20 | 21 | 1,048,576 |

The discrepancy is the largest absolute difference between corresponding
**unwrapped edge increments** in the two states. It is a relative quantity,
not an energy or a bound on the absolute phase of either state.

## The test for indistinguishable histories

Use the [local relaxation rule](RING_RELAX.md) with the same fixed target
in both runs. Write d(i) for the initial difference between the two
vertex phases in full turns. Equal winding makes d periodic. The Lean
source uses half turns internally.

All observations agree through step n if and only if both conditions hold.

1. Every d(i) is an integer.
2. Every d(i+1) − d(i) is a multiple of 2ⁿ.

The first condition describes the initial picture. The second describes
what remains hidden as the system moves. The update averages neighbouring
differences. Twice the new edge difference equals the old difference
between vertices two apart. On an odd ring, walking in steps of two
reaches every site. This lets us recover the extra factor of two in the
condition with each observation.

For the sharp example, add 2ⁿ full turns at just one vertex of any
background, repeating the change periodically. It leaves the winding
unchanged. The condition holds through n and fails at n+1. Conversely,
if a known bound on every edge discrepancy is strictly below 2ⁿ turns,
agreement through step n forces a common integer offset. All future
readings must then agree.

## What a complete record can miss

On odd rings only a common whole-turn offset survives an infinite
record. On even rings put alternating +1 and −1 full turns around the
ring. The initial readings agree with zero and the first averaging step
erases the perturbation. Even a complete record cannot recover it.
The even example loses information permanently and has no delayed split.

The model assumes exact observations of all sites at each discrete step,
a synchronous controller acting on real lifts, and no bound on the initial
lifts for the arbitrary-delay claim. A controller operating only on
wrapped phases would have identical inputs. This is a result about
observability of a specific dynamical system.

[Lean proof](RingDelay.lean) covers the criterion, the sharp bound, the
construction and the infinite-history distinction. Run
`sh atlas/check-ring-delay.sh`. The independent integer simulation
`python3 -B atlas/check_ring_delay.py` checks small profiles, delays
through 100 and even rings including the 28-site example.
