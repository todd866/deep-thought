# When every phase reading has error

Two candidate states share a noisy record if at every site and step
there is a single reported angle within the allowed circular error of
both predictions. Errors may be adversarial and correlated. The dynamics
still use real phase lifts and synchronous averaging with the same
target and winding. Observation errors do not feed back into the update.

## What survives rounding

Below 45° error per sensor, two runs can share a complete record exactly
when their initial difference lies within twice the error at each site
of a pattern that was [invisible with exact readings](RING_BLIND.md).
In turns, that pattern alternates between two integers of the same
parity. On odd rings they must coincide.

To see the threshold, round the difference at each site to a whole turn.
The average of adjacent rounded differences is a multiple of half a
turn. It and the next rounded difference are both within twice the
error of the next true difference. Below 45° their mismatch is strictly
less than 180°, so they agree exactly. In the other direction averaging
preserves a uniform error bound.

At 45° this breaks. Alternate differences of 90° and 450° average to
270° everywhere. Both before and after the update a report can fit both
runs. The unique nearest whole turns initially alternate between 0
and 1, whose average is half a turn. No exact invisible pattern fits.

## One extra sensor

Suppose the two candidates differ by at most 2K turns in their lifted
increments across the first edge, for a positive integer K. Give every
ordinary reading and the extra reading the same error radius.

Mix the two initial lifted phases on that edge with weight 1/(2(K+1))
on the second site, then wrap. If the complete noisy histories and the
extra reading are compatible, the initial profiles must be within twice
the radius at every vertex after removing **one common whole-turn offset**,
provided the radius is strictly below 90°/(K+1).

| K | Weight | Exact ordinary history, extra sensor only | All sensors noisy |
|---:|---:|---:|---:|
| 1 | 1/4 | < 90° | < 45° |
| 3 | 1/8 | < 45° | < 22.5° |
| 9 | 1/20 | < 18° | < 9° |

The [exact-history spacing](RING_PACK.md) is 360°/(K+1). Ordinary
measurement uncertainty allows the whole profile to shift towards a
competing reading by twice the radius. The extra sensor's two error
windows use another twice the radius.

On even rings the boundary is sharp for every single angular readout
whose lifted value shifts by c when all inputs shift by c. Take K+1
alternating profiles, find two close sensor outputs by circle packing,
then shift one profile halfway towards the other reading. This leaves
their edge discrepancy unchanged. At the boundary all measurements
can coincide despite a nonconstant whole-turn ambiguity.

This is approximate recovery under a complete noisy history. The
[finite observation theorem](RING_WINDOW.md) extends this to bounded
profiles with a finite number of snapshots. The
converse assumes translation covariance and allows independent errors
at successive observations. There is no statistical noise model.

[Lean source](RingNoise.lean) proves the rounding criterion in
`noisyClass`, the boundary example in `critical`, the guarantee in
`recover` and the converse in `limit`. Lean uses half turns. Run
`sh atlas/check-ring-noise.sh` and `python3 -B atlas/check_ring_noise.py`.
