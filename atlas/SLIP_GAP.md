# Robustness of the minimum-drag Fibonacci code

Use the unit-duration [drag model](SLIP_DRAG.md) with link coefficient
b > 0 and phase coefficient 3b. All motions have the same prescribed
initial and final phases. Allow a total excess E above the minimum 4bn/3
on every prefix of n sites and every time partition. E is fixed across
prefixes. An allowance of E per site would be a different assumption.

## A sharp gap for changes of route

At site i let s = ±1 alternate with parity. Lift the two rotations to
Tᵢ = s/3 + m and Tᵢ₊₁ = −s/3 + k for integers m,k. The endpoint contribution
above the minimum is exactly

    3b Tᵢ² + b (Tᵢ − 2Tᵢ₊₁)² − 4b/3
      = 4b [m² − mk + k² + s(m − k)].

The bracket is a nonnegative integer. On any prefix, at most E/(4b)
sites can have positive endpoint excess. Below 4b, every rotation must
still be either the signed short third turn or the opposite long two-thirds
turn, with no two consecutive long moves. At 4b, two initial long moves
followed by short moves give a counterexample. This proves sharpness.

The discrete gap applies to net rotations. Timing deviations can have
arbitrarily small positive cost. A substitution between two allowed
messages can also cost zero extra. The rule protects the allowed set,
without protecting an intended message against every possible substitution.

## Reading a motion that runs off schedule

At midtime let u and v be the deviations of neighbouring phase lifts
from the straight lines joining their endpoints. Their link deviates by
d = u − 2v. Splitting the action at the midpoint charges at least

    4b [3u² + 3v² + d²] ≥ (32/5)b d²

above baseline. This follows from d² ≤ 5(u²+v²). If each observed link
displacement has circular error at most η turns with 0 ≤ η < 1/4, a
sufficient condition for exact decoding is

    E < (32/5)b (1/4 − η)².

| Error in each midpoint comparison | Sufficient excess budget |
|---|---:|
| 0° | E < 0.4b |
| 22.5° | E < 0.225b |
| 45° | E < 0.1b |
| 67.5° | E < 0.025b |

Read long when the measured comparison is within a quarter turn of its
starting value and short otherwise. Under this bound all readings recover
the actual route. All [Fibonacci words](SLIP_CODE.md) are still available
because their straight paths have zero excess. No claim of sharpness is
made for the decoding bound. The measurement error applies to the link
displacement itself, with no stochastic independence assumption.

Run atlas/check-slip-gap.sh and atlas/check-slip-code.sh for Lean audits.
The Python tests check the integer formula over 2,738 adjacent lift pairs,
the first forbidden pair, and piecewise-linear timing and readout examples.
This is a classical constrained-path calculation with assumed coefficients.
