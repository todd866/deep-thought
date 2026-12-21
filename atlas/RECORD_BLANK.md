# Preparing a memory when the source and reader start independent

A fixed permutation F acts on a finite system. The source R stays
unchanged under F. The current reading is C. A preparation P must give
the correct reading at every step 1 through L on every supported start.
There is no requirement beyond L. Q is a strictly positive stationary
reference law. Measure preparation by D₂(P ‖ Q), in bits.

Suppose R and C are independently uniform on m symbols under both P and
Q. The minima across devices are

| Permitted preparation | Minimum in bits |
| --- | ---: |
| Can depend on whether the reader initially matches | log₂ m + (1−1/m) log₂ L |
| Support selection preserves the reference match fraction | log₂(1+(m−1)L) |

The second condition means Q(C=R given P>0) = 1/m. Preparing a separate
hidden variable independently of a uniform source and reader under a
product reference suffices. The condition concerns eligibility, even if
probabilities within the support change. Both constructions below preserve
the same uniform distribution of the visible pair under P and Q.

For a fair bit and 1024 steps the optima are 6 and log₂(1025) ≈ 10.0014
bits. The first device needs precise timing only on the half of starts
that must change. This comparison allows different devices. It assigns
no implementation cost to obtaining or using the match information.

## Counting the available correct states

Let A consist of valid starts already reading correctly and B of valid
starts reading incorrectly. Write M for the set where C = R. Then

    Q(A) + L Q(B) ≤ Q(M).

At most one of A now and B at offsets 0 through L−1 can occur. Whichever
occurs, the reading at step L must match the invariant source. Averaging
gives the inequality. The earlier [retention result](RECORD_HOLD.md)
allowed the reference to have arbitrary match frequency. In particular,
its five-bit example at L = 1024 need not have independent visible values
at equilibrium. Requiring a fair reference adds a real constraint.

The first Lean bound needs only Q(M) = 1/m. Weight the Q mass of supported
matches by m and supported mismatches by mL. The total is at most one,
so the log-sum inequality gives D₂ ≥ log₂ m + P(Mᶜ) log₂ L. With the second
condition the same counting inequality forces Q(P>0) ≤ 1/(1+(m−1)L).
Concentration onto this support gives the second bound.

## Sharp devices

Use a uniform reference on triples (r,c,j), with m choices each for
the source and reader. Set a = L for the first device and a = 1 for
the second. Give j exactly a+(m−1)L values starting at zero.

For each r, leave the first a matched states (r,r,j) fixed. Partition
the other matched states into m−1 blocks of length L, one per wrong c.
Make a cycle from (r,c,0) through its matched block and back. Leave all
unused states fixed. This is one reversible rule preserving r.

Prepare r,c independently uniformly. On a match sample j uniformly among
the first a values. On a mismatch set j to zero. Every prepared start
works. Relative to Q the likelihood ratios on these two kinds of starts
are respectively (a+(m−1)L)/a and a+(m−1)L. Taking their mean logarithm
gives the table. For the second device j is always zero.

For a stationary Gibbs reference at temperature T the preparation free
energy above equilibrium equals k_B T ln(2) times the divergence in bits.
No dissipation rate follows. The construction supplies the cycles and
preserves the entire source, so it does not test recall after source removal.

[Lean](RecordBlank.lean) verifies both bounds in nats. The sharp devices
are a paper construction with [enumeration tests](test_record_blank.py)
for 2, 3 and 5 symbols and lengths 1, 2, 7, 32 and 1024. Tests also check
the counting inequality for every stable binary source and binary reader
on every four-state permutation for lengths 1 through 5.

Run `atlas/check-record-blank.sh` and `python3 -B -m unittest atlas/test_record_blank.py`.
