# How much space does a hidden binary history occupy?

The [hidden shift](PHASE_PROBE.md) occupies a compact subset K of the plane.
Every point in K gives the same visible motion. How many labels do we need
to locate the initial state to a given precision, even if we know the
entire hidden history?

## Finite bounds checked in Lean

Use the maximum norm. Record the 2k bits at indices −k through k−1.
[PhaseFractal.lean](PhaseFractal.lean) proves both bounds.

* The 4^k labels all occur. Each label groups states of diameter at most
  1/(8 · 63^k). See `realize`, `count` and `diameter`.
* Any two states closer than 1/(300 · 129^k) agree on the whole window.
  Hence **any** finite encoding whose classes have diameter strictly below
  this threshold needs at least 4^k labels. See `decode` and `lower`.

The bounds apply at different resolutions. They leave a gap in the
optimal number of labels at any one resolution.

The proof exploits the two neighbours in the recurrence. At a matching bit,
the sum of the two signed neighbour differences is between 64 and 128
times the central difference in absolute value. Inward propagation bounds
the influence of distant bits. Outward propagation recovers nearby bits
from the two coordinates. The constants include the change from those
coordinates to two consecutive positive amplitudes.

## From finite records to box dimension

[PhaseBoxDim.lean](PhaseBoxDim.lean) takes every real scale t with
resolution r = exp(−t). Let N(r) be the smallest number of sets of
diameter at most r covering K. The theorem `cover` proves that N(r)
equals the minimum label count. A label gives a set of states. In the
other direction, assign each word one covering set containing its seed,
even if several sets contain it.

For t ≥ log 600, the rate R(t) = log N(exp(−t)) / t satisfies

    log 4 / log 129 − C/t ≤ R(t) ≤ log 4 / log 63 + (log 4)/t
    C = (log 600 / log 129 + 1) log 4.

The lower estimate uses the integer part of (t − log 600)/log 129.
The upper estimate uses one plus the integer part of t/log 63.
Both error terms vanish as t grows. The theorem `dimensions` takes
the liminf and limsup over real t tending to infinity and proves

    log 4 / log 129 ≤ lower box dimension ≤ upper box dimension ≤ log 4 / log 63.

Both dimensions therefore lie between 0.2852 and 0.3347. This result
concerns the initial states on the three-step section. It leaves open
whether the two dimensions coincide. The topological dimension is zero,
as for any Cantor space. The ambient plane has dimension two.

Run `sh atlas/check-phase-fractal.sh` for the finite theorems,
`sh atlas/check-phase-box-dim.sh` for the cover and limit proofs, and
`python3 -B -m unittest atlas.test_phase_fractal` for an independent
rational check using periodic solutions of lengths 3, 5 and 7 blocks.
