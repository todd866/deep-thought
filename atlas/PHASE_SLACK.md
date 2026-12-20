# A half turn of distributed phase deviation restores odd permutations

The [binary ring](PHASE_RING.md) requires an even number of swaps.
Allow continuous phases at the same vertices. A switch accepts a skip
near 0° and a swap near 180° modulo 360°. Its tolerance is the maximum
allowed angular distance from the chosen target, including the boundary.
Between those windows a reading is rejected.

**An odd program becomes feasible precisely when the tolerances around
the ring sum to at least 180°.** This assumes that the ordered wiring
can implement the program with independent switches, every enabled
switch swaps distinct labels, and phases may be chosen freely subject
to the stated comparisons. Each tolerance should stay below 90° for
unambiguous local decoding.

For the fixed 28 switches on eight labels, the common threshold is
180°/28, approximately 6.42857°. One full turn is 2 in the Lean model.

| Per-switch tolerance | Reachable permutations | Odd programs with a positive common reserve |
| --- | ---: | ---: |
| 6° | 20,160 | 0 |
| 180°/28 | 40,320 | 0 |
| 7° | 40,320 | 20,160 |

## Where the restriction goes

An odd number of half-turn steps ends opposite the starting phase.
The deviations must cover at least half a turn to return home. If their
combined allowance is sufficient, distribute exactly half a turn among
them, choosing the same direction. This works with unequal allowances
too. For example, 14 exact switches and 14 allowing 180°/14 suffice.

Each shared vertex has a single phase. Subtracting the ideal binary
phase from that vertex leaves a residual. The allowed residual changes
compose by adding their interval radii, with winding by any integer
number of turns. This proves necessity and sufficiency. It also shows
why the boundary is delicate. At equality every nonzero allowance is
fully used. Tightening just one of those windows excludes all odd
programs again.

The global restriction can disappear while the two local windows are
still far apart. This is a claim about existence of coordinated settings.
Increasing random noise need not improve performance. No dynamics for
forming these settings, maintaining them or resisting disturbances are
assumed or derived.

## Verification

[PhaseSlack.lean](PhaseSlack.lean) proves interval composition and the
full path reduction in `join` and `collapse`, local ambiguity in
`overlap`, and the global criterion in `criterion`. Theorems `uniform`,
`reserve` and `transition` specialise to equal radii, positive reserve
and the universal triangular wiring. Run `sh atlas/check-phase-slack.sh`.

Run `python3 -B atlas/check_phase_slack.py` for an independent check on
168 equally spaced phases. It groups firing patterns by reachable
endpoints and parity, covering all 2²⁸ patterns per example. Reducing
one radius by one grid interval at equality excludes all 2²⁷ odd
patterns. These counts refer to switch patterns, which can encode the
same permutation in multiple ways.
