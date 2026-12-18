# How many states can mimic a drifting record?

Consider the [dyadic bits](DYADIC_RECORD.md), starting at index one.
The simulator is deterministic and autonomous with a reversible update
on finitely many states and one fixed binary output per state. Require
exact agreement for N steps and long-run frequency 1/3. The initial
state lies on a cycle of length p at most the number of states, and
3 divides p because a complete cycle has p/3 ones. Conversely a cyclic
counter can realise any such word. This measures the number of states,
excluding external inputs and the cost of encoding the output rule.

**Every such simulator needs strictly more than 3N/5 states.**
At N = 5·2^k−1 the exact minimum is 3·2^k. With 393,216 states the
earlier construction agreed through index 262,143. A different output
rule on the same cycle agrees through 655,359, the best possible.

## Why this is sharp

Write p = q s, with q a power of two and s odd. Since 3 divides s,
s ≥ 3. The bits at 2q and p+2q differ because s+2 is odd. A periodic
sequence matching through p+2q would give them equal values. Hence

    N < p+2q ≤ 5p/3.

For p = 3·2^k repeat the first p target bits. The base word 010 has
one pulse per three steps and matches the first four target bits.
To double the period, interleave zeros at odd positions and complement
the old bits at even positions. This preserves density 1/3 and doubles
the first mismatch index since the target obeys the same rule.
Thus the first mismatch is at 5·2^k. The target count at p is p/3.

[Lean](PhaseEcho.lean) checks the count recurrence starting at
floor((n+1)/3), the shift identity in `cyclePeriod`, prefix agreement
in `cycleAgreement`, and the strict lower bound in `cycleLimit` assuming
positive p divisible by three and the periodic prefix-count identity.
The reduction from a reversible machine and the binary interpretation
of the interleaving are elementary arguments above.

## Minimum for any horizon

[The solver](dyadic_cycle.py) needs only one candidate per power of two,
plus one candidate with a free suffix.

* For p ≤ N its first p outputs are forced. Check that they have p/3
  ones. For i not divisible by q, i and i+p have identical exponents
  of two. At i=q the parity changes precisely when the exponent in
  s+1 is odd. Otherwise the first change is at i=2q. This determines
  the first conflict exactly. For each q only multiples of 3q in
  (N−2q,N] can work, giving at most one candidate.
* For p > N, if C of the first N bits are ones, write p=3t. Filling
  the suffix is possible iff C ≤ t and N−C ≤ 2t. Choose the smallest
  t satisfying those bounds and 3t>N.

The algorithm considers O(log N) candidates and uses O(log² N)
integer operations with the halving count recurrence. The Python
implementation checks feasibility by construction and provides random
access to the resulting cycle. [Tests](test_dyadic_cycle.py) compare
all horizons through 300 against a direct scan, first conflicts through
period 1,024 against the raw bits and the sharp family through k = 63.

| Required matching bits | Minimum states | State bits |
|---:|---:|---:|
| 1,000 | 768 | 10 |
| 262,143 | 196,608 | 18 |
| 655,359 | 393,216 | 19 |
| 655,360 | 655,362 | 20 |

The last two rows concern the smallest machine that could have generated
the whole prefix. The jump does not measure the energy or memory cost
of writing one bit on an existing machine.

## A one-symbol jump at every scale

Let M = 2^k. At N = 5M−1 the minimum is 3M. At N = 5M it jumps to
5M+1 for even k and 5M+2 for odd k. Thus one more observed symbol
can raise the required state count by a factor tending to 5/3.

To prove this, suppose p ≤ 5M works and write p = qs as above.
Then q ≤ M since p ≥ 3q. For q=M there is no multiple of 3M in
(3M,5M]. For q < M write M/q = 2^j with j ≥ 1. Only the odd number
s = 5·2^j−1 is in (5·2^j−2,5·2^j]. Divisibility by three forces j
odd. But then the exponent of two in s+1 is odd, so the first conflict
is at p+q = 5M. No period at most N survives.

Finally 3C(5M)−5M = (−1)^k (−2) by the halving recurrence.
For even k append a one. For odd k append two zeros. This completes
the word at the first multiple of three beyond 5M with exactly the
right count. The jump is a paper deduction using the first-conflict
criterion, with exact arithmetic tests.

[Imperfect observations](DYADIC_NOISE.md) give the one-exception threshold
and the optimal limiting mismatch fraction.

[Sparse probes](DYADIC_PROBES.md) distinguish these simulators using
selected observations under a known index reference.
