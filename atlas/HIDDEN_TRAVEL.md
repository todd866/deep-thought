# Hiding a phase slip has an exact cost in turns

Start every oscillator at zero phase and end every oscillator one third
of a turn ahead. The path can leave the constrained phase space, but
each oscillator stays on its unit circle and moves continuously.

For every link and every instant, bound the mismatch

    2⁻ʲ |qⱼ / qⱼ₊₁⁴ − 1| ≤ ε.

Measure the travel of mode zero by unwrapping its angle continuously from
zero and counting all motion, including reversals. [HiddenTravel.lean](HiddenTravel.lean)
proves the exact minimum. At ε = 2·2⁻ᴺ it is **4ᴺ/3 turns**.

| Maximum weighted mismatch | Least travel of mode zero |
|---|---:|
| 2 | ⅓ turn |
| 1 | 1⅓ turns |
| ½ | 5⅓ turns |
| ¼ | 21⅓ turns |
| ⅛ | 85⅓ turns |

The threshold matters. At exactly ½, link 2 can reach opposition.
Just below ½, that route is forbidden and the minimum jumps to 21⅓
turns. The entire interval [¼, ½) has this second minimum.

## Why the cost jumps

If link j never reaches opposition, its lifted angle difference cannot
wind once. At the endpoint, its two unwrapped phase advances must therefore
satisfy θⱼ = 4θⱼ₊₁. A budget of 2·2⁻ᴺ rules out opposition for every j < N.
Mode N must still move at least a third of a turn, so mode zero must
traverse at least 4ᴺ times that angle. Allowing reversals cannot lower it.

The [serial route](PHASE_SLIPS.md) attains the bound. Its first mode moves
monotonically to the required angle, then stays fixed while the tail
corrects itself. Thus even a path attaining the minimum can have infinitely
many full link mismatches. The [weighted rate bound](SLIP_SPEED.md) controls
the link errors. It leaves the cost of moving the phases themselves open
until the endpoint and winding constraints are imposed.

## Scope and verification

`eachTrip` supplies a lift for every path. `lowerCore` propagates the
unwrapped endpoint relation. `sharp` gives the exact minimum absolute
net rotation. `minimum` gives the least upper bound on travel achievable
over paths, using every finite ordered partition. `staircase` covers all
positive budgets below 2, with the lower endpoint included.

This is angular travel in the specified oscillator geometry. The model
assigns no inertia, dissipation or energy cost per turn. The result does
not assert that arbitrary sensors see small changes. A sensor following
mode zero can see many rotations.

Run `sh atlas/check-hidden-travel.sh` and `sh atlas/check-tests.sh -p test_hidden_travel.py`.
The controls use exact turns for winding choices, threshold endpoints and
sample partitions of the serial route.
