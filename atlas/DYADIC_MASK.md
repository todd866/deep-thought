# The state cost of scheduling observations

Use the [dyadic identification problem](DYADIC_PROBES.md) with at most S
simulator states, S ≥ 3, and deadline T = floor(5S/3). Give the sampler
a separate autonomous reversible clock with at most H states, 1 ≤ H ≤ S.
At every source step the clock advances by one permutation step. A fixed
subset of its states requests a reading. The requests cannot depend on
the readings. The starting phases and schedule are known. The comparison
can be done offline from the ordered bits. Its storage and the mechanism
that stops the experiment at T are outside the sampler budget.

**The minimum number of readings for exact identification has order
S/√H.** Thus in this clock class, achieving order √S readings by the
deadline requires order S clock states. The shared step is still a
physical assumption. This model replaces an arbitrary choice of sampling
indices with a finite schedule, without deriving the step itself.

## Why a small clock forces more readings

The clock follows a cycle of length h ≤ H. Let A be the r active residues.
Every complete h-step stretch gives r readings, so the total B is at
least r floor(T/h). Suppose B < S/6. As in the sparse-probe proof, each
multiple p of three in (5S/9,S] requires two observed opposite target
bits separated by a multiple of p. Otherwise the probed residues can be
filled consistently and the remaining residues can complete a rate-1/3
cycle. The separation must be p or 2p, and these ranges are disjoint.
So at least D = floor(S/3)−floor(5S/27) distinct separations occur.

For any such separation d from x to x+d, encode

    u = x mod h,   v = (x+d) mod h,   j = floor((u+d)/h).

Then d = v+hj−u and j ≤ floor(T/h). Both u,v belong to A. Hence

    D ≤ r² (floor(T/h)+1),      B² ≥ TD/(8H).

The second estimate uses floor(T/h) ≥ T/(2h) and T/h+1 ≤ 2T/h.
In all cases B ≥ min(S/6, √(TD/(8H))). [Lean](PhaseEcho.lean)
checks the finite encoding bound in `maskCapacity`.

## A clock that attains the order

For H < 3 sample every step. Otherwise choose h = 3Q with Q the largest
power of two ≤ H/3. Activate residues Q and 2Q. For each dyadic q < Q
put m = h/q and take K the largest power of two ≤ √(m/6). Activate
the residues modulo h of

    q(12i+2) for 0 ≤ i < K,
    q(12Kj+c) for all j ≥ 0 and c in {5,11}.

Only finitely many residues occur in the second line. In units of q
the stride modulo m is gcd(12K,m) = min(12K,m), since m is three times
a power of two. Each scale therefore costs at most K+2 max(1,m/(12K))
residues. Summing over scales costs O(√h), giving O(S/√H) observations
including the last partial cycle.

For each eligible p = q(12t+r), r in {3,9}, with q its dyadic factor,
take i congruent to −t modulo K when q < Q. The probe at q(12i+2)
and its partner p steps later are both active and have opposite target
bits by `gridWitness`. The first is at most 2h/3 since 12K−10 ≤ 2m/3.
For q ≥ Q use 2q and 2q+p. Both reduce to Q or 2Q since p is divisible
by 3Q and q/Q is a power of two. The target bits disagree by
`zeroResiduePair`, and 2q ≤ 2p/3. Each pair fits by T.

## Checked example

For S = 393,216 the deadline is 655,360. These are counts for the
constructed masks, without a claim of optimal constants.

| Clock states | Active states | Readings |
|---:|---:|---:|
| 1 | 1 | 655,360 |
| 48 | 16 | 218,456 |
| 192 | 36 | 122,889 |
| 3,072 | 156 | 33,325 |
| 49,152 | 636 | 8,657 |
| 393,216 | 1,788 | 3,249 |

[Scheduler](dyadic_mask.py) and [tests](test_dyadic_mask.py) check the
coverage and deadline against eligible periods and enumerate all binary
masks through period eight for the capacity bound. The asymptotic
tradeoff and machine interpretation are analytical. Adaptive samplers,
external clocks and fallible decisions are outside this lower bound.

[Reversible comparison](REVERSIBLE_READ.md) accounts for the online
verifier and implements a separate clock with its reference table.
