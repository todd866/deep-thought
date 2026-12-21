# One arrival replaces a calibration trial

For m ≥ 2 hidden clock boundaries, the worst-case cost is exactly m−1
fresh trials even when the total disagreement count is unknown. Each trial
allows one nonneutral downstream rotor, neutral phases everywhere else
downstream, control of the source and observation at the far endpoint.
The clock layout is fixed across trials. Time is measured in exact ticks.

The [lower bound](SLIP_SPLICE.md) holds even with the total supplied and
unlimited endpoint histories. Here is the matching observer.

## Make a local choice visible as a delay

Number the source 0 and the endpoint 3m+1. Let g(r) count clock changes
through boundary r, F = g(m), and L = floor(m/2). Prepare site 1 in phase
1. Drive the source at phase 0 on updates 0 and 2L and at phase 2 otherwise.

Site 1 initially signals, goes neutral after one update and signals again
at tick 2L+1. The first boundary determines which signal site 2 samples.
Each later change adds one tick of delay. The first nonneutral endpoint
time T therefore has two disjoint ranges.

| First boundary | T | How to recover F |
|---|---|---|
| Change | 3m + F − 1 < 4m | T + 1 − 3m |
| No change | 3m + F + 2L + 1 ≥ 4m | T − 3m − 2L − 1 |

For 100 boundaries the windows are 300–399 and 401–500. The extra
information costs waiting time. We optimise the number of preparations.

For r from 2 through m−1, take k = g(r−1). Prepare phase 0 at whichever
of 3r−1 and 3r makes j+k odd. By [the adaptive identity](SLIP_FEEDBACK.md)
the new count is k + (3m+F+2−T−j−k)/2 using this trial's arrival T.
Append F. This uses one initial trial and m−2 further trials.
For m = 2 the first arrival alone determines the entire layout.

## Verification and scope

SlipDouble.reading derives the first timestamp from the dynamics.
decode gives both counts. complete proves recovery for every prefix from
the exact timestamp functions, with the later observations justified by
SlipFeedback.reading. The trial count follows by counting the loop above.
The lower bound is SlipSplice.lower. The result concerns identifiability
under controlled preparation in this discrete model. It assumes repeatable
resets and exact detection. It supplies no bound on experimental noise.

Run atlas/check-slip-double.sh and python3 -B -m unittest atlas/test_slip_double.py.
The independent simulator checks every layout through m = 8 starting at 2,
every neutral tail for m = 2, and four 100-boundary layouts.
