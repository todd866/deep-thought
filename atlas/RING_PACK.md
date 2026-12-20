# How precise must the extra phase reading be?

For the [averaging model](RING_RELAX.md) on an even ring, a two-site
measurement achieves the best possible worst-case tolerance among
**all deterministic sensors returning one angle**, including nonlinear
sensors with access to the entire lifted initial state.

## The guarantee

Compare two candidate profiles on m sites, with identical winding
and the same fixed target. Measure their initial vertex differences
in full turns. Assume that after subtracting one common real offset,
every difference has magnitude at most K, a positive integer. This
is a bound on each competing pair, not a separate bound on each state.

Read all sites modulo one turn exactly at step zero and through step
mK² + 1 inclusive. In addition take one noisy reading of the initial
lifted phases. The task is to distinguish candidates up to a common
whole-turn offset. The optimal allowed worst-case error per reading is

    r < 180° / (K + 1).

Equality is insufficient. The time bound is sufficient and may be loose.
Only the single extra reading has noise. The weighting is assumed exact.

| K | Weight on second site | Required error | Last ordinary step for 4 sites |
|---:|---:|---:|---:|
| 1 | 1/4 | < 90° | 5 |
| 3 | 1/8 | < 45° | 37 |
| 9 | 1/20 | < 18° | 325 |

## Why a local measurement is optimal

The [finite cutoff](RING_BLIND.md) applies since the sum of squared
centred differences is at most mK² in turns. After matching that long,
the only remaining ambiguities alternate between two integer differences
of equal parity. Their difference is 2j turns with 1 ≤ |j| ≤ K unless
the candidates are equivalent. Mix the first two lifted phases with
weights 1−a and a, where a = 1/(2(K+1)), then wrap. The two results
are separated by at least 1/(K+1) turns.

For the converse, use K+1 profiles alternating between +j and −j turns,
j = 0 through K. They meet the pairwise bound and have exactly the same
ordinary history forever. Any extra angular sensor must put two of
these readings within 1/(K+1) turns of each other. At half that gap,
an adversary can report the same midpoint for both. Waiting longer,
or using a more elaborate sensor with the same output space, cannot
improve this guarantee.

The sensor needs access to the lifts before the first update. The proof
does not supply a physical implementation, an efficient decoder or a
noise bound for the ordinary history. Odd rings have a different
[observability theorem](RING_DELAY.md).

[Lean proof](RingPack.lean) gives the finite equivalence in `optimal`.
It uses half turns internally. Run `sh atlas/check-ring-pack.sh` and
`python3 -B atlas/check_ring_pack.py`. The independent check enumerates
7,387 small grid placements and verifies 99 exact probe thresholds.
