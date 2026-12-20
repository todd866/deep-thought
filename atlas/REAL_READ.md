# A single real reading at doubling times

Take the [finite-energy oscillator bank](ENERGY_TAIL.md). One sensor
reports a real number at each scaled time

    1/2, 1, 2, 4, 8, 16, …

Even with an unknown constant additive offset, the entire sequence
determines all the initial phases and the offset. There is no reading
at zero. The theorem concerns uniqueness from an infinite exact record.

## What the instrument knows

The [collective sensor](COLLECTIVE_READ.md) sums one rotating mode from
every ring. Here it reports only the projection along a known rotating
reference axis, divided by the known gain 1−d. The constant offset b
is added after this projection and scaling. Physical time is
t = 2s/(6+2d²), with known 0 < d < 1. The reference rotates by πt/2.

[RealRings.lean](RealRings.lean) verifies that the reported value is

    u(s) = b + Re Σⱼ xⱼ exp(iπs/4ʲ),     xⱼ = 2⁻ʲ zⱼ,  |zⱼ| = 1.

This requires a synchronised reference, access to the chosen aggregate
and one real output per sample. It gives no guarantee for a fixed
laboratory axis, intensity alone, unknown clock drift or arbitrary bias.

## Why the intervening readings matter

At integer times the fastest mode with amplitude +i or −i has the same
real projection, zero. Taking only times 1, 4, 16, … therefore fails.
The extra sample at 1/2 distinguishes that pair.

For any absolutely summable spectrum, u(4ᵏ) converges to u(0). Each
fixed mode eventually returns exactly to its starting phase at those
times, and absolute summability bounds the remaining tail. Thus u(0)
is recoverable in the limit without knowing b. For scale k put T = 4ᵏ.

| Difference | Mode k contribution | Bound on slower contributions |
|---|---|---|
| u(T) − u(0) | −2 Re xₖ | (π/3) M |
| u(T) − 2u(T/2) + u(0) | 2 Im xₖ | (π²/60) M |

Here M is the supremum of the coefficient magnitudes. Both combinations
cancel b and all faster modes. The second difference squares the chord
factor, so slower modes contribute quadratically in their phase change.
That smaller bound applies only to the second row.

Apply the table to the difference between two candidate spectra with
identical reports. The two bounds imply M ≤ 4M/5, hence M = 0.
One reading then fixes the bias. [RealRead.lean](RealRead.lean) proves
this and a stability bound for measured differences. Inferring the
baseline from a finite record requires a tail bound. A real number here
has arbitrary precision and is not a single bit.

Run `sh atlas/check-real-read.sh`, `sh atlas/check-real-rings.sh`
and `sh atlas/check-tests.sh -p test_real_read.py`.
