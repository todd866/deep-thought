# A single clock can resolve the oscillator bank

The [earlier protocol](HORIZON.md) needed ever faster feedback. A single
observer with a half-unit minimum gap attains the same order of observation
time. This is a clock in the supplied scaled time coordinate.

## One schedule for all resolutions

For each target s in 0, 1/2, 1, 2, 4, 8, …, compare the biased real signal
with a running threshold at times

    t(s,r) = s + 11 · 2ʳ,    r = 0, 1, 2, …

Each target starts at threshold zero. For rounds 2n and 2n+1, take a step
of size 8·2⁻ⁿ and then 4·2⁻ⁿ. Move up on a strict exceedance and down otherwise.
Keep one threshold per active target. Sort all comparisons by time.
There are finitely many in each bounded interval. No accuracy setting is
needed to decide when to read or which question to ask.

Why 11? A difference of two targets cannot lie strictly between a power
of two and 1.5 times that power. For consecutive rounds the difference
of the shifts is 11·2ʳ, strictly between 8·2ʳ and 12·2ʳ. For rounds at least
two apart it is between 8.25 and 11 times the larger round's power of two.
Thus two targets never compete for a tick. The naive multiplier 1 collides.

## What the bits guarantee

The two shifts at scale n are integer multiples of 4ⁿ. Every faster mode
j < n repeats exactly. The remaining modes together perturb the ideal target
reading by at most 4·2⁻ⁿ. With sensor noise bounded by η, the two comparisons
reduce a threshold error of at most η + 16·2⁻ⁿ to at most η + 8·2⁻ⁿ.

[FixedGap.lean](FixedGap.lean) proves tick uniqueness, causal order within
each target, the deadline and the following ambiguity bound (`anytime`).
After the first 2N comparisons at each of the first 2N+1 targets, every
pair of compatible weighted spectra differs in each coefficient by at most

    30η + 480 · 2⁻ᴺ.

Both candidates may have their own constant bias of magnitude at most one.
All these comparisons arrive by time 6·4ᴺ. Extra observations can be ignored.
With ε = 2⁻ᵈ, η = ε/256 and N = d+10, the bound is below ε (`resolve`).
The selected rectangle costs 2N(2N+1) bits. Together with the continuous
trace obstruction in [Horizon.lean](Horizon.lean), this gives inverse-square
waiting time up to constants even with a fixed minimum sampling gap.

This guarantee concerns weighted coefficients, so it permits large angular
errors in weak modes. It assumes exact clock ticks and programmable thresholds,
and allows the number of active thresholds to grow. No efficient full-state
decoder or physical origin of the clock is proved. Timing uncertainty is a
separate resource worth testing.

Run `sh atlas/check-fixed-gap.sh` and `sh atlas/check-tests.sh -p test_fixed_gap.py`.
The numerical control processes events in time order, tests adversarial noise,
and checks that multiplier 1 produces collisions.
