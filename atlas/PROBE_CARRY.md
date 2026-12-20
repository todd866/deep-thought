# Five bits select the final two readings

Take the [three-symbol detector](PROBE_THREE.md) at error 0.101 with
1,040 possible locations for a positive pulse or silence. At full
capacity it has 22 readings. Before its last two readings, exactly five
bits are necessary and sufficient to select the rest of the policy.

The [lower bound](PROBE_WIDTH.md) requires at least 18 possible final
policies. Here we construct a detector with at most 21. Both numbers
exceed 16 and fit in 32. The [subsequent lower bound](PROBE_RANK.md) proves that all 21 policies
are necessary.

## What the detector remembers

Divide the sites into 21 blocks of 49 and set 11 sites aside.
Begin with block one. Compare the retained block with the next fresh
block using weights +0.10101 and −0.10101 respectively. Their total
squared weight is 0.9998959698. All other weights are zero.

* A reading outside the silence interval confirms a pulse.
* A nonnegative reading inside the interval eliminates the fresh block.
* A negative reading inside the interval eliminates the retained block.
  The fresh block takes its place.

After 20 comparisons only the retained block and the 11 reserved sites
need checking. These 60 sites admit a two-reading detector. Its choice
depends only on the retained block. Up to 2²⁰ continuing sign histories
can therefore share at most 21 final policies.

## Scaling

With n comparisons before the last two readings, N = 60 + 49n sites,
and the same noise bound, the number of final policies obeys

    ceil(N/60) ≤ minimum ≤ n+1.

Rounding the lower bound up to a whole number of bits leaves at most one
additional bit needed by the construction, for every n. The resulting
memory requirement at this stage grows logarithmically with N.

This counts only information passed from the first n readings to the final
two. The schedule, probe weights, step index and implementation resources
are outside that count. The model assumes exact thresholds, known pulse
polarity and adversarial bounded measurement error.

[ProbeCarry.lean](ProbeCarry.lean) proves the block construction, policy
reuse and bit bounds. Run `sh atlas/check-probe-carry.sh` for verification.
