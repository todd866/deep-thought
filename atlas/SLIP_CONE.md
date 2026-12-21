# A reversible update with different forward and backward neighbourhoods

The [distributed timing construction](SLIP_RELAYS.md) is a permutation
even if neighbouring groups disagree on phase. Its forward rule has
radius one. Recovering any old rotor from the new state has radius at
most two, independent of chain length. Two is sharp across the family.

## Why backward dependencies stop

Compare two candidate pasts with identical outputs within two sites of i.
The nearby updated timers fix the old timing choices at i and its left
neighbour. If the old phases at i differ, then i had to move, and its
left inputs had to differ. Apply the same argument one site to the left.
Three consecutive sites always contain an adjacent pair sharing one
timer. Adjacent sites with that shared phase cannot both move. Thus if
the last two moved, the third is stationary in both histories. Its
observed output already fixes its input. This contradicts the proposed
difference. See [inverse_two](SlipCone.lean).

## What synchronisation buys

The theorem synced_one allows two candidate histories with different
unknown times. If each timing pattern is internally synchronised, the
updated timer visible at i fixes whether i moved. If it moved, its left
neighbour was stationary. The old input can therefore be recovered within
radius one. No observer needs the numerical time in advance.

## Why radius one can fail

On five rotors let the boundary controller show 1 while the timing bit
at site 3 shows 0. Sites 1 and 2 both move. Two old states then give
the following observations, using zero-based sites.

| Old phases | New phases at sites 1, 2, 3 | Old phase at site 2 |
|---|---|---|
| 2, 2, 2, 2, 2 | 9, 9, 2 | 2 |
| 0, 8, 8, 2, 2 | 9, 9, 2 | 8 |

Both have the same updated timers. The hidden difference reaches two
sites back because each 9 could have come from either 2+7 or 8+1.

The theorem collision goes beyond the particular update formula.
Any rotor rule with the same access to the two timers and the same
synchronised rotor maps on **all** inputs at phases 0 and 1 is forced
to give that local collision. Site 1 sees only the boundary controller.
Sites 2 and 3 see only the other timer. A scheme writing new rotor data
into auxiliary registers could give the inverse additional evidence.

The witness uses mismatched timers and unrestricted rotor preparations.
It does not establish asymmetric propagation on the synchronised sweep,
entropy production, or a thermodynamic arrow of time. It establishes a
directional difference in the spatial data needed for one exact update
in these variables.

Run atlas/check-slip-cone.sh and python3 -B -m unittest atlas/test_slip_cone.py.
