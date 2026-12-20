# Three symbols suffice for optimal adaptive detection

For any finite number of candidate sites and readings and any nonnegative
error bound ε, the [full-reply detector](PROBE_SCALE.md) can be matched
with one fixed rule for reporting every measurement.

| Noisy reading t | Report | Action |
| --- | --- | --- |
| t < −ε or t > ε | Alarm | Announce a pulse and stop |
| −ε ≤ t < 0 | Negative | Take the negative branch |
| 0 ≤ t ≤ ε | Nonnegative | Take the nonnegative branch |

If the deadline arrives without an alarm, announce silence. Only a binary
choice continues the computation. The third symbol communicates that the
search has ended successfully. The controller can use the entire branch
history. No exact real reading needs to pass between steps.

## Why this works

Take the largest number K of candidates remaining on any silence-compatible
reply of a successful full-reply strategy. By the weighted pair bound, the
first probe budget suffices for a new probe with just two continuing groups
of size at most K. Its strong positive weights trigger an alarm under a
pulse. The two groups of weaker opposing weights each exclude one sign
of reply. Zero weights may remain possible on both branches.

Repeat on each group, using the original worst branch as the induction
hypothesis. This redesigns the probes. Rounding the outputs of an arbitrary
existing strategy need not work. Each new probe has squared norm at most
one over all sites, including those ruled out earlier.

## Why two symbols can fall short

At absolute error 0.1 and two readings, a binary detector handles at most
48 sites. A three-symbol detector handles 60, matching full replies. A
concrete first probe uses 12 weights of 0.202 and two groups of 24 weights
of opposite signs with magnitude 0.101. Its squared norm is 0.979296.
An ambiguous reply leaves at most 24 sites for the final probe.

This establishes the smallest alphabet that works uniformly across the
model. Individual budgets may need less. The pulse has known positive
unit amplitude, there is at most one, and the task only asks whether it
exists. The rule assumes an analogue comparator can resolve the specified
thresholds. It gives no bound on wiring, energy, or controller memory.

[ProbeThree.lean](ProbeThree.lean) verifies the equivalence, binary
separation and replay under all admissible error sequences. Run
`sh atlas/check-probe-three.sh`.
