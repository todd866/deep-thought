# An exact echo when geometric decay exhausts the dimension

Consider a unit vector x in a real space of dimension N + 1, with N at least one. An unknown fixed orthogonal update U produces states vₖ = Uᵏx. Suppose the overlaps with x equal aᵏ for k = 0 through N, with |a| < 1. The [dimension theorem](SILENT_DILATION.md) shows this is the longest possible exact run.

The next overlap has precisely two possibilities

    a^(N+1) ± (1 − a²).

Both are attainable even with the entire sequence of state vectors v₀ through v_N fixed. The ambiguity concerns the unknown update. Giving the observer U would resolve it.

## Where the echo comes from

The recorded states span the space. Both the forward residual r = v_{N+1} − a v_N and the backward residual s = v₀ − a v₁ are orthogonal to v₁ through v_N. They have the same nonzero squared norm 1 − a². Only one direction remains, so r equals s or −s. Its overlap with x is the error relative to extrapolation.

Reflecting the output of U across the hyperplane perpendicular to r produces a second fixed orthogonal map. The reflection leaves all earlier outputs intact and reverses this last residual. The two next readings differ by exactly 2(1 − a²).

## What any forecaster can guarantee

Every real-valued predictor using the full vector history has absolute error at least 1 − a² on some compatible update. Predicting a^(N+1) attains that worst-case bound. With a = 1/20 and N = 100 the two next readings are 20⁻¹⁰¹ ± 0.9975. This example follows from the formulas without numerical simulation.

The result requires exact overlap data, minimum dimension and linear isometric dynamics. No noisy or general nonlinear version is claimed. The word echo refers to the scalar overlap with the initial direction.

[Lean source](SilentEcho.lean) proves saturation, echo size, the alternate map, separation and the predictor bound. Run `atlas/check-silent-echo.sh` to verify all five theorems and audit their axioms.
