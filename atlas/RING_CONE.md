# Two geometries in one chain

[RingCone.lean](RingCone.lean) separates the constraints on when a site can update from the inputs that can change its local state. It uses the [finite cuts](RING_CUT.md) and the [asynchronous implementation](RING_ASYNC.md).

## Distance from completed events

Let d(i) count successful updates at site i. Across all finite reachable cuts, the largest possible lead d(i) − d(j) equals |i−j|. Thus knowing which cuts are possible recovers the chain metric. A single snapshot generally gives only a lower bound. The protocol was built with nearest-neighbour adjacency, so this is a reconstruction result.

The least cut containing completion k at i has depth max(0, k − |i−j|) at each j. The slope constraint forces this lower bound, and the resulting profile itself is reachable. Consequently completion k at i requires completion l at j exactly when

    l + |i−j| ≤ k    (k,l ≥ 1).

This includes the event itself. For distinct events it gives strict precedence. If neither event requires the other, then for every reachable endpoint containing both there are paths to that endpoint in both orders. The proof uses each minimum cut as an intermediate state. It makes no claim that arbitrary choices of many pairwise orders are mutually consistent.

## Which initial values can affect the result?

Fix the schedule of attempted updates. After k successful updates at i, changing a single initial value at j can change the complete cell at i exactly when

    i ≤ j ≤ i+k.

Outside the interval all fields agree, including the meter and both sample slots. Inside the interval a positive impulse strictly increases the current sample. The count alone need not change. This compares numerical inputs with scheduling held fixed. If a scheduler responds to amplitudes, it can introduce additional dependencies.

For example, the third update at site 5 requires two completed updates at site 4. Yet changing the initial amplitude at site 4 cannot change the resulting cell at site 5. Its numerical inputs come from sites 5 through 8. The left neighbour participates in coordination by preventing an overwrite before a required sample has been consumed.

## Verification

Run `sh atlas/check-ring-cone.sh` for the Lean axiom audit. Run `python3 -B atlas/check_ring_cone.py` to check all 2,025 ordered event pairs across the 6,046 reachable cuts of the nine-site example. Of the 990 distinct unordered pairs, 580 have a required order and 410 permit either order. The script also checks 550 impulse responses using integer numerators.
