# When a delayed question forces joint phase coverage

Take d fixed streams, m rounds and one finite register initially blank.
Each round brings one independent uniform angle per stream, in fixed order,
with a deterministic state update after each scalar. Only after round m
does the controller learn which stream j is queried. It receives a fresh
uniform test angle t and gives a sign gⱼ from its register and t.

Write Uⱼ for the sum of stream j. Require, for each j,

    E[gⱼ cos(Uⱼ+t)] ≥ (2/π) αⱼ,     0 < αⱼ < 1.

These are fractions of ideal contrast, not success probabilities. Assume
the entropy of the full sequence of register states, in nats, divided by m
is at most R Σ αⱼ + o(log m), with R = ln(a exp(1) m ln(am))/2 and
a = π²/6. The channel bounds below show this is leading-order efficiency
for path entropy. No bound on the number of named states is assumed.

**Result.** If Σ(1−αⱼ) < 1, a positive fraction of paths must carry all d
running phases together. The [response complex](TORUS_PROBE.md) of states
with high first-harmonic strength in every mode then recovers the homology
of the d-torus between fixed suitable scales after a vanishing fraction
of initial rounds. For Σ(1−αⱼ) > 1 efficient controllers can avoid any
simultaneously active state. Equality allows the active fraction to vanish
and does not settle whether a rare set still carries the topology.

## Why a joint code is required

Condition on a complete register path. Each transition restricts only its
own input angle, so the path event is a rectangle. For channel j write
pᵢⱼ for the transition probability at its i-th angle, given the preceding
state, and define

    hⱼ = −Σᵢ ln(pᵢⱼ)/m,     Qⱼ = exp(−a Σᵢ pᵢⱼ²).

The [path proof](STREAM_COST.md) applies to that channel. The other
coordinates integrate out conditional on the path. Thus E Qⱼ ≥ αⱼ and
hⱼ ≥ R(Qⱼ−exp(−am)). The path entropy per round is Σ E hⱼ, so subtracting
the other d−1 lower bounds gives E hⱼ ≤ αⱼ R + o(log m) separately.

Set Cⱼ = {Qⱼ ≥ 1/m}. The [persistent class proof](PERSISTENT_FLAG.md)
still works at this weaker precision. The active probability tends to αⱼ
by AM–GM and E[hⱼ on idle paths], with the idle indicator included, is
o(log m). On active paths at most √m ln(m)/a of the channel's pᵢⱼ exceed
m^(−1/4). On idle paths the expected fraction below that threshold tends
to zero by the idle entropy budget. Consequently for every channel some
early transition indicator Tⱼ agrees with Cⱼ with probability 1−o(1).
For example, if mean mismatch is εⱼ, take the least-error step in the
first ceil(m√(εⱼ+1/m)) rounds. All d indicators are known by round b=o(m).
Here pᵢⱼ is the measure of the transition cell given the current old
state. It uses no future angles from other channels. We work under the
original joint law throughout.

By the union bound the event C of simultaneous activity has probability

    Pr(C) ≥ 1 − Σ(1−αⱼ) − o(1).

In the strict positive regime replacing C by the intersection of the
early indicators changes conditional laws by o(1) in total variation.
After round b each new vector of running phases is therefore asymptotically
uniform jointly, even conditional on C. Indeed under the early event
each subsequent round adds a fresh independent Haar vector.

The [backwards decoder](PHASE_DECODER.md) applies to each query. At steps
belonging to another stream just average the future decoder without a
rotation. The same martingale proof gives simultaneous tracking on C
since d is fixed and Pr(C) stays bounded below. In each mode compare two
states with the same future angles across all streams. The relevant
suffix sum includes the fresh test angle and is uniform. The [response
distance estimate](BEHAVIOR_LOOP.md) therefore applies. Keep states strong
in every mode. Any fixed small box of joint phases has probability bounded
below on C, so sufficiently accurate tracking gives a retained label near
it. A finite box cover proves joint coverage uniformly at round boundaries
b+1 through m. Taking the strength filter sufficiently close to one and
then m sufficiently large gives the [two-scale torus conditions](TORUS_PROBE.md).
This proves an image in homology, without claiming a homeomorphism of
the machine states with a continuous manifold.

## How sharp is the overlap?

Let W be the ceiling of √(am ln(am)), enlarged if necessary so that
q = sinc(π/W)^m ≥ max αⱼ. Partition each angle into W equal bins.
Use the very first bin to select a mask of active streams. Give stream j
exactly kⱼ = ceil(Wαⱼ/q) active positions in the mask table. Place the
idle intervals consecutively around the cyclic table, wrapping as needed.

Accumulate active indices modulo W, including the initial digit if its
own stream is active. Ignore idle streams and return a constant for them.
Answer active queries by the cosine sign at the stored centre sum plus t.
Every first-bin choice leaves independent uniform within-bin rounding
errors. Thus achieved fractions are exactly q kⱼ/W. The initial transition
costs at most ln W in path entropy and each later active digit contributes
ln W. This meets the stated budget. Overlap of the explicitly active
streams is exactly max(0,1−Σ(1−kⱼ/W)), tending to the union-bound floor.
For large m these flags also identify Cⱼ: active transitions have probability
1/W except possibly the first, which records its digit when active.
An inactive stream has at least m−1 deterministic transitions.
Inactive queries have zero first-harmonic strength once the mask is set.

For m = 1000 and two targets 0.4, both streams achieve 0.402036 of ideal.
With consecutive idle intervals the joint fraction is zero. Aligning both
idle intervals gives the same scores and joint fraction 51/111. The same
per-task scores can conceal different joint representations. With two
targets 0.8 the consecutive construction has overlap 93/111.

[Code](late_query.py) and [tests](test_late_query.py) check mask schedules,
equal-score controls and exact bin integration on a small example.
[Lean](PhaseParity.lean) checks the budget and weighted coverage reductions.
The probabilistic and topological arguments remain analytic. In a
12-round test with targets 0.60 and 0.55, varying the last digit pair
reached all 64 active state pairs. Common test angles gave persistent
ranks (1,2,1) from 0.26 to 0.42. The theorem covers fixed scales and
makes no dimension-uniform claim as the number of channels grows.

[Shared-information optimum](MASK_ENTROPY.md) distinguishes efficient schedules using how much information persists across rounds.
