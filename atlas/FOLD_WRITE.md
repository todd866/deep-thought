# Writing a bit by temporarily opening a fork

In the [folded graph](FOLD_CUTS.md), index the N possible neighbouring
pairs by x modulo N. Choose 0 < a ≤ N/2. Closing one fork redirects the
two arrivals that would normally land at 0 and a to each other's exits.
Thus the two updates are

    open     x ↦ x+1 mod N
    closed   x ↦ swap(0,a)(x+1 mod N)

Both preserve the required snapshot overlap for the reflection x ↦ a−x.
Both are reversible. The closed rule circulates independently inside
[0,a) and [a,N). The bit is true in the first interval. Closing the fork
holds the bit indefinitely while the phase keeps moving. For N ≥ 3, the
bit can be recovered from an unordered neighbouring pair.

## Exact control limit

Choose a finite schedule in advance, identical for every starting phase.
With at most t open steps and any number of closed steps, the maximum
number of initial phases whose final bit differs from its initial value is

    2 min(t,a).

Each opening can change the bit at only two current phases. Every prefix
of the schedule is injective, so these correspond to only two initial
phases. Independently, any permutation can move at most a phases out of
the smaller interval and at most a into it. For attainment open for
u = min(t,a) consecutive steps. Exactly [a−u,a) and [N−u,N) cross the cut.
Close again to retain the result. Extra openings are optional.

For N = 7 and a = 3 the counts are 0, 2, 4 and 6 for budgets 0 to 3.
The three-opening pulse works on every initial true phase. Phase 3 is
the only miss for a blind toggle. More generally when N = 2a+1 the same
pulse misses only phase a. On any odd N no permutation of the same
states toggles every phase. A probability interpretation of the fraction
of successful phases requires a uniform initial phase distribution.

## Scope

This is a controlled write from a known side and an optimal partial
toggle when both sides are possible. It cannot reset every possible
state to one bit value. Each successful write preserves the information
needed to undo it. The external schedule supplies the duration and the
choice of gate. Its implementation, energy cost and possible autonomous
generation remain open. The count does not cover feedback with additional
memory.

[Lean](FoldWrite.lean) and [tests](test_fold_write.py). Run
`atlas/check-fold-write.sh` and `python3 -B -m unittest atlas.test_fold_write`.
The tests enumerate all eight-step schedules for N from 3 through 13
and check the readout and consecutive pulses through N = 45.
