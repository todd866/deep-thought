# How much can a single nonlinear cell distinguish?

For any n ≥ 1 there are two ensembles of input histories with the same
law for **every adaptive transcript of fewer than n raw pulse readings**.
Starting from +3, the [cubic cell](MAJORITY_PROGRAM.md) crosses zero for
every history in one ensemble and stays positive for every history in
the other. The cell receives the whole history. A separate observer
records whether a crossing ever occurred.

## Construction

Draw an n-bit word uniformly from either the even or odd parity class.
Hold it fixed for the run. In a common public order visit each even
n-bit mask once. Each block begins with a +6 reset and then compares the
word with the mask one coordinate at a time. Send −r on a match and +6
on a mismatch. A reset maps every allowed state to +3.

Choose the same r for every comparison. The response after n consecutive
matches varies continuously with r. At 1/12 it is positive. At 3 it is
at most −3/4. Choose r between these values for which it is −1/24.
Every earlier response is positive because a nonpositive state followed
by another match would stay at or below −1/12. After any partial block
the cell state depends only on the length of its trailing run of matches.
Thus a crossing occurs exactly at the end of a fully matching block.
The schedule can implement any acceptance set by enumerating its members.

## What the observer can learn

Fix a transcript. Each queried pulse tests only one coordinate, even if
the choice of coordinate and mask depends on all earlier answers. Flip
an untouched coordinate. This pairs each even word giving that transcript
with an odd word giving the same transcript. The empty transcript also
gives equal class sizes. With equal priors, fewer than n raw readings
therefore give success probability exactly 1/2. Randomised policies follow
by conditioning on their independent random seed. All n readings in one
known block recover the entire word.

[Lean](RunLength.lean) checks the tuning, saturation, block semantics,
acceptance condition, full read and adaptive transcript count. The
periodic schedule is described by quantifying over its masks. A fixed
reset pulse contains no information and can be skipped. Run
`sh atlas/check-run-length.sh` for all 13 theorem audits.

## A ten-bit case with a margin

With ten bits each class has 512 words. Nine readings give no advantage.
The physical input schedule uses 512 blocks of 11 pulses, or 5,632
updates. The [interval check](check_run_length.py) separately verifies
all 1,024 match patterns with nominal pulses −0.277 and +6, each allowed
to vary independently by up to 0.012. Every required sign has absolute
margin above 0.00119. Run `python3 -B atlas/check_run_length.py`.
The error guarantee concerns classification by the cell. Errors visible
to the observer that encode extra information could invalidate blindness.

This extends the [two-time example](PAIR_LAW.md) to arbitrary observation
order by using ensembles and a designed schedule. It does not give two
individual periodic signals with identical higher-order cyclic statistics.
The comparison schedule costs (n+1) 2^(n−1) updates for parity. The single
cell does not store the schedule or the final crossing flag. No speedup
or claim about spontaneous physical organisation follows.
