# A loop and a retraced arc with the same continuous record

Imagine a sensor that sees one coordinate exactly and the magnitude of the other. Can perfect continuous observation recover the topology of the trajectory's image?

**Smoothness alone is insufficient.** There are two infinitely differentiable periodic trajectories with exactly the same record at every real time. One image is homeomorphic to a circle. The other is homeomorphic to a closed interval. Lean also checks directly that there is no homeomorphism between those images.

## How to hide a fold

Let g(y) be exp(−1/y) for y positive and zero otherwise. All derivatives vanish at zero. Write y = sin t and use the trajectories

    loop(t) = (cos t, g(y) − g(−y))
    arc(t)  = (cos t, g(y) + g(−y)).

At most one of the two terms is nonzero. Taking the absolute value of the second coordinate therefore produces identical continuous records. No sampling schedule applied to this record can distinguish the two histories.

At t = π/2 and 3π/2 the loop passes through (0, ±1/e), while the arc visits (0, 1/e) twice. The loop retains the distinction between the upper and lower halves. The arc is a graph over [−1,1] because its second coordinate depends only on the magnitude of sin t. The extreme points have zero velocity in both parametrisations. The maps are smooth in time. The loop is a topological embedding of a circle, with no claim of a regular smooth embedding at the turns.

## A boundary imposed by analyticity

If real-analytic scalar signals f and g on the entire real line have equal magnitudes everywhere, either f = g everywhere or f = −g everywhere. If f and g differ anywhere, they differ on a neighbourhood, where magnitude equality forces f = −g. The analytic identity principle extends that equality across the line. A fixed reflection preserves topology. Thus this sensor can hide the fold in the smooth class but cannot do so in the analytic class with exact observations. No claim about stability under measurement noise follows from this argument.

## Higher-dimensional interpretation

With independently selectable phases, one copy per channel gives a product of circles or a product of intervals, with identical observed vectors for every phase assignment. For n channels these are an n-torus and a closed n-cube. The product statement also holds for arbitrary index sets in the product topology. It does not assert that a single time trajectory fills the product or that all product spaces have the same dynamics.

This differs from the [harmonic sampling example](LAG_ORBIT.md), where changing sample times resolves the ambiguity. Here the sensor discards a sign before any sampling occurs. A signed observation at 3π/2 resolves this particular pair. The result concerns images of parametrised trajectories. It does not identify the full phase space of a physical system, and the retraced arc need not be a complete state for an autonomous evolution.

[Lean source](SmoothFold.lean) · Run `sh atlas/check-smooth-fold.sh` for the proof and axiom audit.
