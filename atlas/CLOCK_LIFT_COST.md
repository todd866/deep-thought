# How much motion can a finite clock record hide?

Take the period-three channel of the [odd clock bank](CLOCK_COMPLETION.md).
Place its readings 0, 1, 2 at thirds of a turn on a circle. At sample
time n/2^k, the channel reads n times the modular inverse of 2^k,
modulo three. We ask whether an ordinary rotating phase could produce
the same measurements.

**Every finite depth has a smooth explanation.** At maximum depth K
use the unwrapped phase, in turns,

    f_K(t) = (−2)^K t / 3.

This one rotation matches every grid from depth zero through K, for
every nonnegative sample index. The key identity is −2 ≡ 1 modulo
three. Two fine steps reproduce one coarse step, modulo whole turns.

| Finest interval | Signed turns per tick of this rotation | Minimum travel in one tick |
| --- | ---: | ---: |
| 1 | +1/3 | 1/3 |
| 1/2 | −2/3 | 2/3 |
| 1/4 | +4/3 | 4/3 |
| 1/8 | −8/3 | 8/3 |
| 1/4096 | +4096/3 | 4096/3 |

The sign change describes the minimum-travel affine fit when we change
the finest grid. No individual fitted rotor has to reverse in flight.

## A cost for every interpolation

Between consecutive exact readings any real lift of the phase must
move by at least a third of a turn. The sum of absolute increments at
the sample times is at least 2^K/3 and the rotation above attains it.
Any extra movement between readings only increases total variation.
If the permitted circular error at each sample is ε turns, the verified
lower bound on that sum becomes 2^K(1/3 − 2ε). This latter bound is
informative for ε below 1/6 and need not be sharp.

An independently known speed limit V in turns per tick would therefore
exclude fits whenever 2^K(1/3 − 2ε) exceeds V. This consequence uses
the usual bound on travel by speed times duration. A dynamical law or
an energy cost for real oscillators is not assumed here.

## A sharper obstruction across all resolutions

**One continuous phase fits every grid if and only if ε ≥ 1/3 turn.**
For arbitrarily large k, samples 0, 1, 2 of grid k all lie very close
to time zero. They visit the three different marks. A continuous phase
must stay close to its initial value there. No single centre can lie
strictly within a third of a turn of all three marks. At equality the
constant phase zero works.

The order of quantifiers matters. Perfect measurements on a finite
collection of these grids leave a smooth rotation possible. Extending
the same trajectory to every finer grid is a much stronger demand.
This concerns the modular model with the specified circle readout.
It does not show that physical clocks follow this sampling law.

[ClockLiftCost.lean](ClockLiftCost.lean) checks exact agreement, the
step and travel inequalities, an attaining continuous rotation, the
obstruction at zero and the sharp error threshold. Its travel quantity
is the finite sum on the finest grid. Run `atlas/check-clock-lift-cost.sh`
for all six Lean results and `python3 -B atlas/check_clock_lift_cost.py`
for the independent integer check through depth 15.
