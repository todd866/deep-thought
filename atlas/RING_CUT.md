# What the whole chain remembers

[RingCut.lean](RingCut.lean) gives a static description of the [asynchronous chain](RING_ASYNC.md). A cut assigns each site its number of completed updates. This depth is a mathematical description. The site stores only its residue modulo three alongside its samples and pulse meter.

## Reachability without choosing an order

Starting from zero, a cut is reachable by finitely many successful updates exactly when its depths vanish beyond some site and neighbouring depths differ by at most one. Between two such cuts, pointwise comparison is necessary and sufficient for forward reachability. If some sites still need updates, choose one of minimum current depth among them. The target slope bound forces both neighbours to be at least that far along. Updating this site reduces the finite remaining deficit by one. The realised theorem translates the resulting path into actual local cell operations.

The pointwise maximum of two finite cuts is reachable from both and is their least common continuation. A site at depth d has completed precisely its first d local events. Thus the maximum combines the two sets of completed events without selecting an order for unrelated updates.

## What can be reconstructed

Adjacent tag differences modulo three uniquely determine slopes in {−1,0,1}. Equal tag fields therefore imply that the two depth fields differ by one constant multiple of three. For finite cuts the untouched tail fixes that constant to zero. Reading all the tags determines the completed events, while their full chronological order can remain ambiguous. A known untouched boundary suffices. A run of zero tags alone does not certify that boundary.

For any finite prefix and any k, the hiddenDepth theorem constructs two reachable cuts on one path with identical complete cells throughout the prefix, separated by 3k successful updates at every observed site. The initial alternating signal averages to zero on its first update. From depth two both sample slots are zero and no pulses have been recorded. The cuts have flat observed regions followed by descending ramps. Looking farther out reveals the difference. This concerns two snapshots of a silent example, not continuous monitoring or arbitrary input signals.

## How many orders?

With sites 0 through 8 active and site 9 held at zero, there are 6,046 reachable cuts. The final staircase (9,8,7,6,5,4,3,2,1,0) takes 45 successful updates. Exactly 9,089,652,103,099,495,366,221,612 different site sequences reach it. Waiting attempts are excluded. The same initial profile gives the same final cells for all those sequences.

Run `sh atlas/check-ring-cut.sh` for the Lean axiom audit. Run `python3 -B atlas/check_ring_cut.py` for the finite counts. It enumerates legal updates and independently enumerates static slope patterns, decodes every tag field, and checks forward and reverse counts at every cut. The numerical count is a computation. The general reachability and reconstruction results are Lean theorems.
