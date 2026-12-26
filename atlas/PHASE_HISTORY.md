# A clock visible only in three readings together

Take three independent fair binary signs A, B and C. At each step multiply
each sign by a fresh independent sign with respective means a, b and c.
Observe AB, wait i steps, observe BC, wait j steps and observe CA. Each
reading has an independent multiplicative error with known mean u.

Every individual reading is fair. Every pair is independent and fair.
The joint law of the three readings x, y, z in {−1,1} is

    P(x,y,z) = (1 + xyz u³ (ab)^i (ac)^j) / 8.

The same A occurs in the first and last readings, so its memory must span
both gaps. B spans the first and C the second. The C sign at the second
reading is still fair and independent of A and B. A fair redraw of A
anywhere between its appearances removes the entire timing signal.

## Which elapsed intervals are identifiable?

Write p = ab and q = ac. For positive p and q with pq < 1 and u nonzero,
the following statements concern the exact laws across repeated trials.

- If p = q, two histories give identical laws exactly when their total
  spans agree. The placement of the middle reading is invisible.
- If p and q differ, run a second experiment with the same gaps and
  exchange b and c. After dividing the triple moments by u³, their product
  is (pq)^(i+j). This fixes the total. Dividing the first rescaled moment
  by q^(i+j) gives (p/q)^i, fixing the first gap and hence the second.
  A second experiment suffices. Some rate choices already identify both
  gaps in one law.

For a = b = 1/2 and c = 1/4 the first experiment gives 2^−11 before noise
for both (4,1) and (1,3). The swapped experiment gives 2^−14 and 2^−9.
These are distinctly different spans even though all the pairwise data
are identical. Small signals demand many trials. A single three-bit
observation does not determine either gap.

## Generalisation of network closure

The [network theorem](NETWORK_CLOSURE.md) extends to independent hidden
signs with arbitrary means. Represent initial phases and increments as
separate factors. In any product of readings, a factor occurring evenly
contributes one. Each factor occurring oddly contributes its mean.
An odd occurrence of a fair factor kills that term. This accounts for
the difference between retained memory and a reset.

[PhaseHistory.lean](PhaseHistory.lean) proves the expansion, three-reading
law, pair blindness and identifiability results for rational parameters.
The model supplies discrete steps, independent increments, known rates and
the order of observation. It identifies a way to infer elapsed changes,
without deriving the underlying clock. The Lean calculation uses the
aggregate persistence of each sign between its two appearances. The test
checks the trajectory model directly with exact rational probabilities.

Run `atlas/check-phase-history.sh` and `python3 -B atlas/test_phase_history.py`.
