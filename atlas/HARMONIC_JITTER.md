# When one hidden phase drifts before measurement

A common input error and separate readout errors lead to different design
rules. The previous [output error result](HARMONIC_SLACK.md) assumed a fixed
input phase. Here each candidate input can drift by up to ε turns in either
direction. Every harmonic sees that same shifted input and reports its
phase exactly. A receiver knows which channels survived.

## Exact capacity for arbitrary families of surviving channels

Choose N ≥ 2 messages before the loss. For each permitted surviving set S,
take the gcd of its positive harmonic orders. Let G be the largest of these
gcds. The family and each surviving set are finite and nonempty.

**Reliable discrimination is possible exactly when 2 N G ε < 1.**

The statement covers any prescribed collection of failure patterns.
For at most s erasures it suffices to examine exactly s erasures, since
extra readings can only help. The bound is strict for closed error balls.

| Six orders, same maximum order | Four lost, worst G | Supremum drift for one bit |
|---|---:|---:|
| 1, 2, 4, 8, 16, 32 | 16 | 5.625° |
| 3, 5, 7, 11, 13, 32 | 1 | 90° |

In the first row, 16 and 32 might be all that remain. A shift by 1/16
turn leaves both readings unchanged. In the second row every surviving
pair uniquely specifies the shifted phase. Pairwise coprimality suffices,
including composite orders. There is no requirement for prime frequencies.

## Why a single code reaches every bound simultaneously

Two phases produce identical readings on S exactly when their difference
is killed by multiplication by g = gcd(S). This follows from the order of
the difference in the circle group. Thus the joint record identifies
phase modulo 1/g. In the worst surviving set, N centres on that shorter
circle have a gap at most 1/(GN). Its midpoint gives an ambiguous pair
when ε reaches half that gap.

Choose centres i/(GN) for i from 0 to N−1. Each other quotient has
circumference at least 1/G. The consecutive gaps and the wraparound
gap are therefore all at least 1/(GN). This works even when the different
gcds do not divide one another. For example orders 6, 10, 15 together
resolve the phase uniquely while their three pairs have gcds 2, 3, 5.

For a divisibility chain the first s losses are worst. All later channels
are functions of the first surviving channel. With dyadic orders, G = 2^s
regardless of how many more high orders are available.

## Verification and limits

HarmonicJitter.lean proves aliasing with bounded errors, chain reduction
and capacity, the gcd collision criterion and the family theorem. Run
atlas/check-harmonic-jitter.sh for the Lean check and axiom audit.
The separate Python test enumerates common zero shifts directly and checks
the proposed code in 1,008 small cases plus the examples. Optimality comes
from Lean. These results do not include simultaneous output noise. Exact
joint inversion can be poorly conditioned when measurements are imprecise.
The 16-fold comparison concerns this model, not measured oscillator hardware.
