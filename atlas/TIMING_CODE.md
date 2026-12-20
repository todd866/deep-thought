# Equal action can hide an entire timing sequence

Fix the visibility constraint N, nonnegative summable mode weights, any finite
observation cutoff M and any positive action tolerance. One cutoff K ≥ max(N,M)
works for every infinite binary sequence. All constructed paths have the same
endpoints, agree through mode K throughout the trip and have exactly the same
quadratic action, within tolerance of the [minimum](PHASE_ACTION.md).

For bit k, read the mismatch between mode K+2k and the fourth power of the next
mode. It reaches opposition exactly once, at 1/3 for true and 2/3 for false.
Different sequences therefore give different paths. Even an exact action
measurement alongside the full observed trajectories cannot resolve one bit.

## Construction

Use the minimum-action path through K. In the tail, write phase in turns as
(t + a min(t,1−t))/3. Alternate a = 0 with a = ±3/8 chosen by the bit.
The selected mismatch in turns is −t ∓ min(t,1−t)/2 modulo one.
The two half-trip velocities exchange places when the sign changes, preserving
the integrated square. The midpoint grid attains the action bound.

In radians the common excess equals (9/64) times the sum of the minimum
mode costs over K+1, K+3, … . Summability makes this arbitrarily small.
With strictly positive weights exact minimisation still forces synchrony.
Near minimisation permits a fixed timing gap in arbitrarily weak links.

The sequence is supplied in the path choice. Reading all bits requires access
to arbitrarily weak modes. This model gives no finite-noise communication
guarantee, physical preparation cost or mechanism for generating the sequence.

[Lean](TimingCode.lean) proves allowed, sameHead, timing, exactCost and
arbitrary. Run `sh atlas/check-timing-code.sh` and
`python3 -B -m unittest atlas.test_timing_code` from the repository root.
