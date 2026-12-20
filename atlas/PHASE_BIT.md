# One bit selects the exact record budget

Suppose the first reports come from one of the two [equal-power families](PHASE_SPECTRUM.md)
and their number is known, N = 7m with m ≥ 2. At every frequency their
powers agree. Yet one fixed comparison recovers the minimum extra storage
required for exact input recovery in the [drift and jitter model](PHASE_SPACING.md).

Use F(t) = Σⱼ exp(i t yⱼ)/N at t = 100π/3. Measure the real part of
F(t)² conjugate(F(2t)). Even with absolute error strictly below 1/98,
the following rule works for every size.

| Measured value | Family | Minimum extra bits |
| --- | --- | --- |
| Above 27/686 | A | 5m + 2 |
| At or below 27/686 | B | 6m + 1 |

At 700 reports the choice is between 502 and 601 bits. The decision
selects the budget. Recovering the input still requires the extra record.

## Why the threshold stays fixed

Each report cluster has m equally spaced points. Reflecting them about
their centre cancels the sine terms in the centred amplitude. The centre
phase cancels between the fundamental and second harmonic. At both
frequencies every centred cosine is at least 4/5, so the common normalised
multiplier lies between (4/5)³ and 1, hence between 1/2 and 1.

The seven cluster centres contribute real coefficients 34 and 10.
After normalisation the first reading is at least 17/343 and the second
at most 10/343. Their midpoint is 27/686 with half-gap 1/98.

[PhaseBit.lean](PhaseBit.lean) proves the comparison and connects it to
the encoding lower and upper bounds in `optimal`. The error allowance
applies to the scalar reading. Perturbing report locations could also
change the required budget. No universal classifier for arbitrary
signals or claim about physical measurement cost follows.

Run `sh atlas/check-phase-bit.sh` from the repository root.
