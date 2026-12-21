# The price of locating hidden clock disagreements

For m boundaries, suppose the total number of disagreements is supplied.
Start each trial afresh. The observer may choose any of the 14 phases
at one rotor, any neutral phase at every other rotor, and any deterministic
source policy using the full endpoint history. The layout stays fixed.

**The worst-case number of such trials is exactly m−1 for m positive.**
The [adaptive construction](SLIP_FEEDBACK.md) supplies the upper bound.
The new lower bound allows even infinite observation per trial.

## A hidden change with a strictly local test

Take the layout with cumulative disagreement count floor(r/2) at
boundary r. Its successive disagreement decisions are 0,1,0,1,... .
For each r strictly between zero and m, exchange decisions r and r+1.
The total stays fixed. Only cumulative count r changes, by one.

[SlipSplice.identical](SlipSplice.lean) proves that this exchange is
invisible unless at least one rotor in the triple

    3r−2, 3r−1, 3r

starts outside the neutral set. This holds even if every rotor outside
the triple starts arbitrarily. The numbering starts with source zero.

The proof shifts the affected trajectories by one update. The inputs
to their first extra kicks are supplied by the triple. Neutral inputs
add at most a half-turn, which no subsequent control distinguishes.
At either edge of the shifted region the sampling difference falls on
a held phase. The endpoint lies outside the shifted region and its
entire phase sequence agrees exactly. Equal responses to every source
sequence imply equal responses under feedback.

## Why adaptation cannot bypass the bound

Consider the trials actually chosen along the baseline layout's response
history. If some triple is missed, its exchanged layout produces all
the same replies. A deterministic adaptive observer then makes the same
choices on that layout, including when to stop. The theorem must_touch
formalises the distinguishing requirement for this realised list.
Theorem lower injects the m−1 disjoint triples into the trial set when
each trial permits only one nonneutral rotor.

For 100 boundaries the exact cost is 99 trials. The
[two-pulse construction](SLIP_DOUBLE.md) attains this even without
a supplied total. Arbitrary interventions during propagation,
internal readout and multiple nonneutral rotors per trial are different
access models.

Run atlas/check-slip-splice.sh and python3 -B -m unittest atlas/test_slip_splice.py.
