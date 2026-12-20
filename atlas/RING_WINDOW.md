# A finite observation time independent of chain length

Consider two candidate initial phase profiles under the same
[synchronous local rule](RING_RELAX.md). The lifted difference evolves
by averaging each site with its right neighbour. Every site is observed
modulo a full turn at every step. Each reading can have arbitrary error
strictly bounded by a common radius below 45° (equality to the chosen
radius is allowed).

Assume the candidate differences, after subtracting one common real
offset, have magnitude at most K full turns at every site, with K a
positive integer. Choose any integer k with K(3/4)^k < 1.

**If both candidates can fit the same noisy observations through step
3k, they can fit a common noisy record forever.** Equivalently, if the
allowed records must eventually become disjoint, that happens by step
3k. The result holds on every finite ring with equal winding and on a
one-sided infinite chain indexed by the natural numbers.

| K in turns | Sufficient last step, starting at 0 | Number of snapshots |
| ---: | ---: | ---: |
| 1 | 3 | 4 |
| 3 | 12 | 13 |
| 9 | 24 | 25 |
| 100 | 51 | 52 |
| 1,000,000 | 147 | 148 |

This is a worst-case distinguishability result. A particular later
observation can still rule out a candidate. The claim concerns the
existence of a common continuation. Each snapshot covers **every**
site, so on the infinite chain it is itself infinite. Observation time
and total information collected are separate resources.

## Why the time bound loses its dependence on size

Below 45°, the [rounding theorem](RING_NOISE.md) turns a shared noisy
history into a trajectory of whole-turn differences. Let S shift the
profile one site, A = (I+S)/2 average it, and Δ = S−I take a difference.
One difference after three averages has a useful cancellation.

    Δ A³ = (S⁴ + 2S³ − 2S − I) / 8

The absolute coefficients sum to 3/4. Applying the operator k times
bounds the kth difference at step 3k by K(3/4)^k turns. The initial
rounded profile has diameter at most 2K turns, so constant offsets
drop out at the first application. Once the bound is strictly below
one turn, integrality forces the kth difference to vanish everywhere.

A bounded sequence with constant first difference has zero slope.
Repeating this argument shows that the rounded profile is constant
at the cutoff. Its subsequent averages preserve that constant, and the
residual errors stay within tolerance. The proof uses boundedness in
place of a closing edge. It does not require the real phases to have
converged by the cutoff.

The bound is sufficient. The [delayed split construction](RING_DELAY.md)
already needs a logarithmic number of steps in the worst case with
exact observations. The optimal constant remains open.

## Recovering the initial profile

With the additional [two-site measurement](RING_PACK.md) at step zero,
and error radius strictly below 90°/(K+1) on every reading, compatible
initial profiles differ by at most twice that radius at each site
after removing one common whole-turn offset. This holds on the infinite
chain too. Boundedness forces any rounded predecessor of a period-two
profile to be period two, leaving just the alternating ambiguity for
the extra measurement. The even-ring counterexample at equality in
`RingNoise.centeredLimit` satisfies the same centred bound, so no
translation-covariant single-angle sensor improves this uniform threshold.

For a 28-site ring and K = 9 the earlier sufficient exact-record
bound was step 2,269. This proof gives step 24 even with bounded noise.
The first bound used total squared discrepancy across all sites.
The new bound uses a local difference and the largest discrepancy.

[Lean proof](RingWindow.lean) gives `window` and `finiteRecovery`.
Run `sh atlas/check-ring-window.sh`, `sh atlas/check-ring-noise.sh`
and `python3 -B atlas/check_ring_window.py`. The independent finite
checks use 19,607 profiles and 21 delayed splits.
