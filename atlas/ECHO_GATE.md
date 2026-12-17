# A registration rule independent of traversal speed

Take the oriented straight orbit on a flat phase torus from
[return events](ECHO_ENTRIES.md), with unit direction e. Fix a ball of
radius R < π and an angular length 0 < L < 2R. Emit a single pulse when
the orbit has travelled L inside the current visit, provided it is still
strictly inside. Discard incomplete progress on exit. A chord of exactly
L therefore emits nothing. We count a crossing once even if the path
pauses on the surface.

This is a proposed rule. It uses a metric, an orientation and a
threshold. The rule supplies an ordered set of candidate writes without
a prescribed rate of passage. A physical memory capable of retaining
those writes is a separate assumption.

## A local geometric test

In the unique lift near the centre, write the current phase as y = b+xe
with b perpendicular to e. Set h = √(R²−‖b‖²). The visit covers
−h < x < h. Entry to the current point has length x+h. Thus the pulse
occurs precisely on the cap

    ‖y−Le‖² = R²,      ‖y‖² < R².

Indeed the two roots are x = L±h and only L−h can be inside. The shifted
norm is evaluated in the same lift, without a second reduction modulo
2π. The phase and direction suffice to locate a pulse even if no
elapsed duration or prior entry time was stored. The continuous signal
must still be monitored to catch a crossing.

Every orientation-preserving reparametrisation traverses these points
in the same order. For example, replacing arc length s by s(u) = u+u²
on u ≥ 0 changes the parameter interval required for a pulse. Reversing
direction reflects the cap. Both orientations qualify the same complete
chords but generally write at different points. This rule alone cannot
select an arrow of time.

## An exact comparison for finite paths

A pulse exists iff 2h > L, equivalently the path crosses the smaller
open ball of radius ρ = √(R²−L²/4). Its half-chord g obeys
g² = h²−L²/4. Relative to inner entry the pulse lags by

    L−h+g = L − (L²/4)/(h+g),      strictly between L/2 and L.

The write may precede closest approach if h > L. Inner entries and
pulses interleave, one pair per qualifying visit. In every half-open
segment of the ongoing orbit their counts differ by at most one, since
only the two boundaries can split pairs and their errors have opposite
signs. This convention uses the complete visit even at the start of
the observed segment. Restarting progress there changes the experiment.

## What fraction becomes a record?

For log-prime directions, use the long-run entry formula per unit arc
length for each ball. For m ≥ 2, the fraction of visits producing pulses is

    f_m = (ρ/R)^(m−1) = (1−L²/(4R²))^((m−1)/2).

No choice of speed enters this event ratio. Per turn of coordinate j
with e_j > 0, the long-run pulse count is
V_(m−1) ρ^(m−1) / ((2π)^(m−1) e_j). This ratio compares two event
streams directly. Neither is assigned a duration.

At fixed L/R the fraction falls exponentially with dimension. With
L = c R/√m it tends to exp(−c²/8). Exactly half the visits qualify at

    L = 2R √(1−2^(−2/(m−1))).

This predicts a cost of demanding persistence in the linear model.
Adding independent directions can suppress completion even conditional
on a visit. A criterion based on accumulated progress over several
visits or an evolving metric need not have this law.

## Why a pulse cannot supply its own permanent counter

If a continuous real function of the compact torus gave the cumulative
count by subtracting its endpoint values, all counts would be bounded
by its range. The positive asymptotic pulse count per turn contradicts
this. Even a measurable finite-valued monotone counter fails almost
everywhere under uniform starting phases. Its value and its value after
a fixed translation have identical distributions. Applying a strictly
increasing bounded function such as arctan shows a nonnegative increment
must vanish almost surely. A sufficiently long segment has a positive
probability of a pulse. This argument also applies to an enlarged
system with an invariant probability law and the same monotonicity
requirement. A finite cyclic counter can wrap, and an unbounded history
can retain the count. Neither conclusion establishes thermodynamic
irreversibility.

[Lean](PhaseEcho.lean) checks the shifted cap, qualifying radius and
strict lag bounds. The counting and invariant-measure arguments are
analytical. [Tests](test_echo_gate.py) compare both counts over 100,000
turns of the log 5 coordinate with log 2 as partner, R = 0.4 and L = 0.6.
Of 13,863 complete visits, 9,168 qualified. All matched inner entries
one for one and satisfied the cap and lag equations numerically.

[Long-run count errors](ECHO_DISCREPANCY.md) compare the spherical
gate with a slab at the same mean rate and persistence threshold.
