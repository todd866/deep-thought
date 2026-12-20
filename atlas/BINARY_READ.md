# One bit per visit, many independent observers of the same signal

In the [real sensor model](REAL_READ.md), an observer can discard the analogue
readings entirely. Split the scheduled comparisons among countably many observers.
Give each observer only its own bits and the public schedule. Any one observer's
infinite record uniquely identifies all the initial phases and the unknown
constant sensor bias, even after finitely many wrong bits and with additive
measurement errors tending to zero. The records are disjoint, but correlated.

## How the observer asks a different question on each return

Write the calibrated signal as the real part of
\(Y(s)=\sum_j x_j e^{i\pi s/4^j}\), plus bias. For rings, \(x_j=2^{-j}z_j\)
with unit complex phase \(z_j\). The general theorem assumes absolute summability.
At slot \(n\), unpack nested natural-number pairs into a target index \(k\),
rational threshold label, observer number and repetition number. Decode invalid
labels as zero. Sample once at scaled time

\[
s_n=4^n+2^k/2.
\]

Save whether the noisy biased real signal exceeds the threshold. These times
strictly increase because \(k\le n\). No state information goes into the schedule.

Every mode with \(j<n\) completes an integer number of cycles during the shift
by \(4^n\). The remaining discrepancy is bounded by
\(2\sum_{j\ge n}|x_j|\), which vanishes. If two candidate noiseless readings at
the target differ, choose a rational strictly between them. Every observer gets
that question arbitrarily late. Once both errors and return discrepancies are
small enough, the bits must disagree. A tie can flicker forever without affecting
this argument. The previous doubling theorem then identifies the spectrum and bias.

## Scope and handoff

[BinaryRead.lean](BinaryRead.lean) proves strict ordering, recurrence, coverage,
comparison and uniqueness. The theorem `determine` allows any retained set that
keeps every target and threshold arbitrarily late. The theorem `rings` specializes
this to one observer. This is uniqueness given a whole infinite stream. A finite
prefix has only finitely many possibilities and cannot distinguish all phases.
The clock, reference, threshold control and slot identities are supplied. In
particular, a fixed unknown additive error can mimic a change in bias. No finite
decoding time, thermodynamic saving or general result for arbitrary frequencies
follows. The discrete schedule is external to the dynamics.

Run `sh atlas/check-binary-read.sh` and `sh atlas/check-tests.sh -p test_binary_read.py`.
The numerical checks reduce phases before floating-point evaluation. The next
question is how to schedule comparisons for a specified finite accuracy given
an explicit bound on noise and spectral tails.
