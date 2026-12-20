# One extra sample can protect an infinite record

For the [real oscillator sensor](REAL_READ.md), a single missing reading
can destroy uniqueness even if every other reading is exact. **One
additional measurement chosen in advance can protect against the loss
of any one scheduled reading.** Suitable times exist in every open
interval, including before the first scheduled reading.

This is a statement about an infinite record, a known missing index,
exact measurements and a constant sensor offset. It gives no bound
on the effect of noise and no procedure for detecting a corrupted
reading at an unknown index.

## Why every slot matters

Let m start at zero. The normalised sensor reports

    u(s) = b + Re Σⱼ xⱼ exp(iπs/4ʲ),     sₘ = 2ᵐ/2.

First restrict the spectrum to j < N. All readings from m = 2N onward
are the same baseline. There are 2N real coefficient coordinates and
one unknown offset b. The first 2N readings and the baseline determine
them by the infinite uniqueness theorem. This real linear map between
spaces of equal finite dimension is therefore onto.

For any chosen m, take 2N > m. One can produce a unit reading at m
with zeros everywhere else. Call this finite spectrum's continuous
response, including its offset, pₘ(s). The possible offset change
matters because a constant baseline can conceal part of the spectrum.
Combining two such responses can cancel their offset changes while
retaining a nonzero response in at least one of the two slots.

These differences really occur in the original finite-energy family.
Shrink a finite difference vector by a common positive factor until
each coordinate is a chord of the circle of radius 2⁻ʲ. Use its two
endpoints as the two candidate coefficients. All later phases can be
identical. This proves the following worst-case failures.

* With unknown constant offset, deleting any chosen reading permits
  different phase assignments agreeing on everything retained.
* With known offset, deleting any chosen pair suffices. Some single
  deletions also suffice, including the first reading at 1/2.

[Erasure.lean](Erasure.lean) verifies the finite linear argument and
chord geometry. [PhaseErasure.lean](PhaseErasure.lean) proves both
failures for the oscillator meter.

## The repair

Every pₘ is real analytic because its spectrum is finite. It is
nonzero at its own scheduled time. Hence the set of times where it
is nonzero is open and dense. By the Baire category theorem, the
intersection of these countably many sets is dense.

Choose one such time s. If two candidate records differ only in slot
m by c, subtract the corresponding spectra and offsets. Their
difference has the same doubling readings as c pₘ. Full-record
uniqueness forces these responses to agree at all times. Agreement
at s now implies c pₘ(s) = 0, so c = 0. If the spare itself is lost,
the original record is complete.

[OneSpare.lean](OneSpare.lean) verifies density and repair for
absolutely summable spectra. The oscillator meter reduces to this
normalised signal with the calibrated rotating reference described
in [RealRings.lean](RealRings.lean). The proof does not select a
particular usable time. The regression tests check 1/4 for the first
12 impulses only. A sample at zero fails for every impulse because
it just repeats the limiting baseline.

Run the three audits with `sh atlas/check-erasure.sh`,
`sh atlas/check-phase-erasure.sh` and `sh atlas/check-one-spare.sh`.
Run the numerical controls with `sh atlas/check-tests.sh -p test_erasure.py`.
