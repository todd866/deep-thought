# The bit cost of resolving an infinite oscillator bank

[BinaryRead](BINARY_READ.md) established uniqueness in the infinite limit.
Here we change the schedule and ask how many bits suffice at finite precision.
The state has unit complex phases zⱼ and weighted coefficients xⱼ = 2⁻ʲ zⱼ.
Measure uncertainty by the largest distance between corresponding **weighted
coefficients** of any two states consistent with the record. A weak oscillator
may still point in completely opposite directions under this metric.

## Two bounds for the same precision

For diameter at most 2⁻²ᵖ, where p is a natural number, [Lean](FiniteBits.lean)
checks the following.

* `minimum` requires at least p² bits for every fixed-length binary encoding,
  even with direct access to the phases. Give each of the first p phases
  2ᵖ possible real coordinates equally spaced on the upper unit semicircle's
  horizontal axis. Two different words differ in some weighted coordinate
  by more than the target diameter. All 2^(p²) words need distinct records.
* `finiteRecord` suffices with N(2N+1) bits for N = 2p+8. Each candidate may
  have its own constant bias of magnitude at most one and its own adversarial
  additive errors of magnitude at most 2⁻ᴺ. Equal records force the requested
  diameter bound on every coefficient.

Thus the order of growth is quadratic in the number of binary places of
absolute precision. The constants differ. The lower bound already applies
to the noiseless, zero-bias subset. For example, p = 8 gives 64 to 1,176 bits
for a diameter of 1/65,536 with sensor error at most 1/16,777,216.

## What a bit buys

Use the real calibrated signal at 2N+1 target offsets, zero and the pairs
4ᵏ and 4ᵏ/2 for k below N. For each offset s, start a threshold at zero.
At round r starting at zero, read one bit comparing the noisy signal with
the current threshold. Move it up for a strict exceedance and down otherwise,
by 3 times 2^(-r-1). Only the bits are needed to replay these moves.

Offset index i and round r use time 4ⁿ+s with n = N+iN+r. These visits are
strictly ordered since offsets lie between zero and 4ᴺ. Each late visit
repeats all modes below n exactly. The total drift is at most 4·2⁻ⁿ.
After m comparisons the threshold is within η + 4·2⁻ᴺ + 3·2⁻ᵐ of the ideal
biased reading for noise bound η. The differences used by the existing
[real inversion](REAL_READ.md) eliminate the constant bias. The resulting
coefficient diameter is at most 30 times this threshold error (`window`).

## Limits and handoff

This is a worst-case ambiguity guarantee. It gives no efficient decoder for
a compatible infinite state. The last sampling exponent is N+N(2N+1)−1.
Exponential waiting, exact timing, reference calibration and threshold control
are substantial resources. The schedule arithmetic and bit count follow from
the definitions. Lean checks the recording implication and the packing bound.
No physical speedup or emergence of time is assumed or established.

Run `sh atlas/check-finite-bits.sh` and `sh atlas/check-tests.sh -p test_finite_bits.py`.
The finite controls include an adversarial noise example. The next open question
is whether the same bit order is possible with much shorter waiting times.
