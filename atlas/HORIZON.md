# How long can a slow phase stay hidden?

For the scalar sensor of [Finite bits](FINITE_BITS.md), let ε = 2⁻ᵈ be the
allowed diameter of the weighted coefficients. Assume pointwise additive
error at most ε/256. The worst-case observation horizon from time zero is
of order **1/ε²** in scaled time, allowing arbitrarily fast comparisons.
One more binary place multiplies both benchmark horizons by four.
The constants are far apart. This is an order bound.

## Even a continuous trace can be ambiguous

[Lean](Horizon.lean) theorem `hidden` constructs two infinite banks that
agree everywhere except mode d. Its two possible phases are +i and −i.
Their coefficients differ by 2ε, but their contribution to the real trace is
±ε sin(πt/4ᵈ), up to orientation. For |t| ≤ 4ᵈ/1024, the magnitude is at most
ε/256. The midpoint trace fits both banks throughout this interval, with
zero constant bias. Sampling faster or choosing queries adaptively cannot
separate two identical observed histories. This argument uses worst-case
error, which may vary with the candidate state, and only one real quadrature.

## One return is enough for the upper bound

Set N = d+9. In the earlier schedule each new bit waited for another power
of four. Instead, use one common shift 4ᴺ and visit the offsets 0, 1/2, 1,
2, 4, …, 4ᴺ⁻¹ in order. At each offset take N adaptive binary comparisons
spaced by 2⁻ᴺ / (8(N+1)). The thresholds use only previous answers at that
offset. The calibrated signal changes by at most eight times the elapsed
scaled time (`speed`). Motion during a burst therefore costs at most 2⁻ᴺ
in additional reading error. The earlier recurrence and bisection estimates
then apply.

* `ordered` and `deadline` put the distinct visits in order by time 524288·4ᵈ.
* `resolve` proves that equal records force every weighted coefficient to
  agree within ε, allowing independent constant biases of magnitude at most
  one and independent bounded errors.
* The record uses N(2N+1) bits. The earlier packing lower bound still applies.

These are limits on the ambiguity of an ideal measurement, with the origin,
frequencies and reference supplied. The exponent comes from the model's
amplitude 2⁻ʲ and period 2·4ʲ. It is not a universal time law. The protocol
requires shrinking intersample gaps and immediate feedback. At d = 32 even
the first two scheduled times coincide in ordinary binary64 arithmetic.
The controls use exact rational timestamps and reduce phases before conversion.

Run `sh atlas/check-horizon.sh` and `sh atlas/check-tests.sh -p test_horizon.py`.
A natural next question is whether a fixed minimum sampling gap changes the
optimal time order. The present lower bound survives that constraint.
