# A binary clock beyond the observed wall

Fix any finite observation radius in the square-barrier wave. Choose k
large enough that the wall at k² lies beyond it. In the newer register
flip the bit at k² + 1. The walls stay fixed and the rule is unchanged.

| Chamber index k | Gap 2k + 1 | Blank period | Edited period |
|---:|---:|---:|---:|
| 1 | 3 | 3 | 4 |
| 2 | 5 | 5 | 8 |
| 4 | 9 | 9 | 16 |
| 8 | 17 | 17 | 32 |
| 16 | 33 | 33 | 64 |

[EdgeWave.lean](EdgeWave.lean) proves the general edited period 4k.
At update 2k the initial pattern appears at the opposite edge. Reversing
the spatial indexing gives the other half of the cycle. At every strictly
intermediate update in either half the older register has an active
interior bit, ruling out an earlier return. The original blank period
2k + 1 is HistoryOdd.exactPeriod in the pinned wave.

The theorem farEdit applies the initial condition to the actual square
pattern and uses its invariant wall. Both registers at every site through
k² agree with the unedited wave at every nonnegative integer update.
These statements concern the original discrete dynamics.

## What follows on paper

With k = 2ᵇ the chamber period is exactly 2ᵇ⁺². The complete chamber frame
determines the update modulo that period because the intervening walls
make the chamber autonomous. Repetition of a frame inside the first
cycle would otherwise force an earlier return. The position of the edit
selects the clock length. One bit is changed in a prepared array whose
size grows with the requested period.

## What a complete local movie cannot decide

[HiddenHalf.blind](HiddenHalf.lean) proves that for every finite radius r,
one can choose a chamber beyond it such that the two waves agree at every
site from −r through r at every nonnegative update. The unedited orbit
closure admits a continuous square root and the edited one does not.
Both use the [same definition](WAVE_AUDIT.md). The edited preparation
depends on the radius. There is no claim that one different initial
state agrees on all finite windows at once.

Here is the obstruction. Suppose F is a continuous half-step on the
edited orbit closure. It commutes with the update because F² is that
update. Approximate the state after F by some ordinary iterate n, matching
through the far wall of the chamber and far enough for continuity of F
to guarantee agreement through that wall after a second application.
The wall preserves the first agreement through n further updates.
Consequently updates 1 and 2n match throughout the chamber. Advance
both by 4k − 1. The first has returned, so the second has returned after
an odd number of updates. The theorem evenReturn rules this out.

The conclusion concerns observers with fixed spatial reach in a model
with perfectly shielding walls. It does not cover growing observation
windows, interventions that remove a wall, or dynamics with leakage.

## Check the limits

[Exact finite enumeration](check_edge_wave.py) checked 5,100 flips,
both registers and every interior position for odd gaps 3 through 101.
Away from both walls the observed period was twice the gap. That formula
remains a conjecture. The script also partitions all 265,719 interior
states without extra walls across gaps 2 through 12 into cycles. Each
gap had exactly one odd cycle, suggesting a sharper classification.
These exhaustive finite checks do not prove either pattern at larger gaps.

Run atlas/check-hidden-half.sh for the combined proof and
python3 -B atlas/check_edge_wave.py for the numerical checks.
