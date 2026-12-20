# Which clock best supports a rhythm?

An observer sees t modulo D at tick t, has q internal states, and
deterministically updates its state and output from those two inputs.
There is no second clock. Suppose the required sequence first becomes
periodic at tick T and its repeating tail has least positive period P.

The minimum number of states is exactly

    ⌈T/D⌉ + P / gcd(P,D).

The first term counts clock cycles touched by the startup. The second
counts the different alignments between the clock and the repeating
tail. It is the order of D modulo P, or the number of distinct offsets in
the target cycle reached by stepping D ticks at a time.

| Clock period D | States for P = 12, T = 0 | States for P = 12, T = 9 |
| ---: | ---: | ---: |
| 4 | 3 | 6 |
| 6 | 2 | 4 |
| 8 | 3 | 5 |
| 12 | 1 | 2 |

A longer clock cycle can require more memory. Refining by a multiple
of the previous period can never increase the requirement.

## Why equality holds

Among q+1 clock returns, some state repeats. If the first occurrence
is at block a and the next at block a+b, determinism forces identical
output tails. Hence aD ≥ T and P divides bD. The least positive such b
is P/gcd(P,D), and a+b ≤ q.

For the converse, label each block boundary by the entire output tail
starting there. Equal tails have the same output at any clock offset
and the same successor tail after a block. They therefore admit one
consistent transition and output table. The initial blocks and one
complete cycle of tail labels suffice. Lean proves existence without
charging for the size of the lookup table.

The [binary clock result](MEMORY_CLOCK.md) is recovered for T = 0 by
taking D a large enough power of two. These are exact noiseless results
for an indicated clock phase. They do not assume a physical origin for
the clock.

[Lean proof](BlockMemory.lean) · `sh atlas/check-block-memory.sh` ·
`sh atlas/check-tests.sh -p test_block_memory.py`
