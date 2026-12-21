# The exact cost of finite hidden speed

On a unit interval, let V(t,z) be a jointly continuous visible complex
signal going from 1 to each requested unit phase z. Let H be a real
hidden amplitude. Assume |V|² + H² = 1. Let L and K be positive uniform
Lipschitz bounds in time for V and H respectively. Distances are measured
in the complex plane and on the real line.

The sharp feasible region is

    4/L² + 4/K² ≤ 1.

[PhaseFrontier.lean](PhaseFrontier.lean) uses a = 2/L and b = 2/K.
The theorem `necessary` proves a² + b² ≤ 1. The theorem
`sufficesOnBoundary` constructs jointly continuous signals at every
positive point of equality. Interior budgets follow by increasing a
and b proportionally to the unit circle, which tightens both speed caps.

## Why the two costs add in squares

Winding forces V to vanish for some request. Take the shorter interval
from that zero to an endpoint. Orient it from the endpoint towards the
zero and double its duration to c ≤ 1. At elapsed rescaled time t the
two amplitudes satisfy

    |V| ≤ (c−t)/a,    |H| ≤ t/b.

The sum of the squared upper bounds is smallest at t = cb²/(a²+b²).
It must still be at least one. Hence c² ≥ a²+b².

## A path that attains equality

During the first half use rescaled time t from 0 to 1. Increase H at
rate 1/b until (V,H) = (a,b). Then decrease V at rate 1/a until
(V,H) = (0,1). Conservation determines the other component on each
segment. The proof bounds finite differences across the switch as well.
Reverse this arc in the second half, multiplying the visible component
by z. At the join V is zero, so every request fits continuously.

For equal caps the minimum is 2√2 each. If K = 4, L must be at least
4/√3. Letting K grow without bound recovers the visible limit 2 in
[the earlier window result](PHASE_WINDOW.md).

These are component speeds for a normalised signal. They do not bound
the speed of all microscopic coordinates or identify a physical clock.
The theorem uses a continuous family of requests. A single predetermined
rotation can move around the visible circle without ever going hidden.

Run `atlas/check-phase-frontier.sh` to reproduce the theorem and axiom checks.
