# Exact phase recovery has no uniform noise margin across bandwidths

Two distinct harmonics can recover a shared phase exactly and still give
very poor guarantees once their readings have finite precision. Here we
ask only for a single bit. The encoder may choose *any* two phases.
Both readings survive. Source drift is common to both channels on each
hypothesis. Readout errors can vary independently. All bounds are closed.

## A fixed decision with a moving threshold

For each integer n ≥ 0 choose harmonic orders 4 and b = 4n + 5.
Allow each candidate source to drift by up to 60°. Lean proves that a
reliable binary code exists if and only if the readout error per channel is

    ε < 180° / (b + 4).

The two orders are always coprime. The threshold is positive for each
fixed pair, but tends to zero as the maximum frequency increases. Thus no
positive precision allowance works for this entire family. The phase
space of the input stays one-dimensional throughout.

## The size of the jump

Let E = 180°/(b+4). The exact supremum of tolerable drift, optimised over
all binary encodings, is 90° − ε/b for 0 ≤ ε < E. At E it becomes
90° − 180°(n+2)/(4n+9). Equality at the drift supremum allows confusion.

| Orders | E | Left limit of drift | Drift supremum at E |
|---|---:|---:|---:|
| 4, 5 | 20° | 86° | 50° |
| 4, 45 | 3.67347° | 89.91837° | 45.91837° |
| 4, 405 | 0.44010° | 89.99891° | 45.11002° |
| 4, 4005 | 0.04490° | 89.99999° | 45.01122° |

The jump approaches 45°. This concerns worst-case distinguishability.
It makes no prediction of an abrupt change in average error probability.

## Proof mechanism

Work in turns. Suppose ua − vb = 1 for nonnegative integers u,v.
A phase difference z hidden by readout noise has both a z and b z
within 2ε of zero on the circle. The identity recovers z by subtraction,
so its circular norm is at most 2ε(u+v). At 2ε(a+b)=1 the bound is attained
by r = (u+v)/(a+b) when r ≤ 1/4. Indeed a r = v + 2ε and b r = u − 2ε.

If no allowed pair hides a larger displacement and one pair hides ±r,
the antipodal code is optimal. It survives when 2δ < 1/2 − r. Conversely
every proposed difference is within 1/2 − r of one of ±r, so once the
inequality fails even a redesigned code can be confused. In our family
take a = 4n+5 and subtract n+1 copies of order 4.

The same argument closes the earlier [six-channel calculation](JOINT_NOISE.md).
Since 5×13 − 2×32 = 1, at 4° readout error the pair hides exactly as much
as 56° of displacement. Every other allowed pair hides less. The exact
drift criterion is δ < 62°, verified by NoiseCliff.exact_four_degrees.

Run atlas/check-noise-cliff.sh for eight Lean statements and the axiom
audit. The separate interval solver in atlas/test_joint_noise.py tests
the formulas directly from the overlap of closed measurement intervals.
