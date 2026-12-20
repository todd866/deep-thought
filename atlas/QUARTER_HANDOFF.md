# Quarter threshold research handoff

Start with [the derivation](QUARTER_GATE.md). The Hetzner audit at 608cec3 passed
164 public theorem axiom checks in 23 modules. The 38 quarter tests
also passed. Use the package-aware runner below. Plain discovery from
atlas/ can resolve atlas.py instead of the package and fail imports.

Hetzner also passed the full test.sh --require-baselines suite using
the f09e323 atlas and test runner over af35909 in an isolated directory.
The 447 atlas, 833 model and 3 harness tests passed. The fixture reader
reported 5 empty and 7 inhabited. Anchor and the independent ProofPatch
proxy were checked from saved receipts, without new external runs.

Run from the private repository root after checking the routing rules in
AGENTS.md. The cloud script reads committed sources only.

    bash private/check-oscillators-cloud.sh --quarter
    sh atlas/check-tests.sh -p 'test_quarter*.py'

QuarterRetract and QuarterClosed establish the strict and closed regimes.
QuarterCircle, QuarterLoop and QuarterWinding prove integer loop classes
for positive three-state stochastic matrices at 0 < c ≤ 1/4. QuarterSpeed,
QuarterNoise, QuarterCapacity and QuarterSchedule treat lifted phases.
QuarterDesign.closedCriterion optimises the recurrence with loop closure.
Use quarter_schedule.design and witnesses with fractions in units of π.

QuarterReadout.phaseModel and loopBijection now prove that normalised
(U,W) induces a bijection on based loop classes. QuarterLift.existsLift,
signed and coordinates establish continuous lifting, the sign convention
and polar equations. QuarterTravel.travel now proves the speed bound
directly for loops on the unit interval with differentiable entries in
the interior. QuarterSample.samples supplies QuarterSchedule.accepts
from matrix observations and gapwise derivative bounds. Its distinguish
and uniform theorems conclude Path.Homotopic for the two loops. QuarterPair.realize now
proves the converse at sample points for all admissible spans, including
odd spans. QuarterInterpolate.commonRecord now constructs continuous
matrix loops for the entire interval of windings, with Trace and
verified signed winding. QuarterExact.bound, exactSpan and maximalRecord
now give the exact diameter and an attaining record for continuous
loops. QuarterTiming.designIff and uniqueIff now prove
the optimal nonadaptive schedule criterion for actual unit interval
times. Use quarter_schedule.sampling_times for exact rational placement.
QuarterAdaptive.noAdvantage and adaptiveIff now prove the same
worst-case guarantee for deterministic timing based only on previous
measurements. The paired record is causal once the target span is fixed.
The regression test exercises 72 combinations.
QuarterPrior.fixed, attain and adaptive give the sharp score for the
finite cue model. The first strict gain needs three windows, since
two fixed probes cover two windows. The 100-window example uses a
100-valued cue. See QUARTER_GATE.md for the C¹ construction and noise
margin. QuarterCue verifies the matrix observation scores, continuity
of the lifted angle and endpoints. Its ambiguous theorem proves that
two slots sharing a first reading defeat any common follow-up time.
Next formalise the Frobenius midpoint bound and nearest-cue decoder.
The sharp threshold in QUARTER_GATE.md is a paper proof. Address
speed separately before comparing larger families at fixed duration.
Keep the fits relaxation explicit. It omits nonnegativity, so check
wheelNonneg separately. The physical interpretation and priority in the
literature remain open. No entropy or emergent-time claim follows yet.
