# What survives a wrong or missing bit?

Use the same autonomous reversible binary simulators as in
[the exact cycle calculation](DYADIC_CYCLE.md). Keep the long-run pulse
rate exactly 1/3. We relax only the comparison to the target record.
A mismatch is one position on which the two words differ. Allowing
one mismatch is different from receiving a randomly corrupted record.

## One exception cancels the state jump

At N = 5M with M = 2^k the least possible cycle length is **3M** if
one arbitrary mismatch is allowed. Exact agreement requires the first
multiple of three strictly above 5M. The 3M cycle already agrees for
5M−1 positions, which proves feasibility. Erasing the final observation
also suffices. An arbitrary prescribed erasure need not suffice.

For the lower bound take any p < 3M divisible by three, write p = qs
with q a power of two and s odd. Then q ≤ M/2. The target bits at
2q and 6q have opposite parity to their respective partners 2q+p and
6q+p. These pairs are disjoint since s is odd. They fit inside 5M
because if q = M/2 then s < 6 is an odd multiple of three, hence p = 3q, and otherwise q ≤ M/4. A p-periodic
output makes at least two errors. [Lean](PhaseEcho.lean) proves this by
halving even candidate periods in `twoConflicts` and `oneErrorLimit`.

## A fixed positive error fraction changes the scale

For a fixed p = qs, the minimum limiting mismatch fraction is 4/(9q).
It is attained by a period dividing p. The proof uses the residues
modulo p, each visited equally often.

* Outside multiples of q the target bit is fixed within each residue,
  since the exponent of two is below the exponent in q.
* On multiples qj, each residue fixes j modulo the odd integer s.
  Within that progression j is uniform modulo every power of two
  in the long run. The fraction with exponent l is 2^(−l−1), with
  tail beyond any fixed cutoff bounded by the corresponding geometric
  tail. Hence the odd exponent frequency is 1/3. Complementing when
  the exponent in q is odd changes the conditional one frequency
  to θ = 2/3. Otherwise θ = 1/3.

Every output one should go to a residue of highest target one frequency,
since changing an output from zero to one saves twice that frequency
minus one in conditional error. Thus match the stable residues first.
The stable residues contribute p/3−θs ones per period in the mean,
since the target frequency is 1/3. This leaves exactly θs output ones among
the s ambiguous residues, an integer because 3 divides s. The resulting
mismatch is 2θ(1−θ)/q = 4/(9q).

With S ≥ 3 available states, choose the largest power of two Q ≤ S/3.
No eligible cycle can have q > Q. A length 3Q cycle attains the optimum
4/(9Q). At S = 393,216 this is one mismatch per 294,912 symbols on
average. The errors need not be evenly spaced. The bound holds for a
fixed simulator on an infinite record. It does not give exact finite
error counts for every prefix.

## Checks

[The solver](dyadic_cycle.py) fits any given period to a finite record
including erased positions by sorting the integer savings in each
residue. It returns the minimum mismatch count and an attaining word.
The finite fit at N = 655,360 and p = 393,216 has one error.
[Tests](test_dyadic_noise.py) compare against exhaustive words, verify
the small one-error thresholds, and check the asymptotic optimisation
using rational residue frequencies. The long-run result is analytical.
