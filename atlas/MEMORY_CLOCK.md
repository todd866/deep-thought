# Which rhythms must the observer supply?

A binary odometer exposes t modulo 2ⁱ at every level i. Its full state
never repeats along the natural-number orbit. Give a deterministic
observer q memory states. At each tick its current state selects a
continuous function of the whole clock. That function returns a discrete
output and the next memory state. There is no external time input.

Every output eventually repeats. For an output periodic from the start
with least positive period P = m·2ᵈ, m odd, the minimum number of memory
states is exactly m.

| Least period | Minimum states |
| ---: | ---: |
| 12 | 3 |
| 15 | 15 |
| 16 | 1 |
| 24 | 3 |
| 1,024 | 1 |

One state means no changing memory. The result counts internal states.
It gives the observer free access to arbitrarily deep finite levels and
does not charge for the output rule or its lookup table.

## The argument

Combine all q possible state-dependent rules into a single continuous
discrete observation. By [finite factorisation](FINITE_OBSERVER.md) that
whole table repeats every D = 2ⁱ ticks for some i. Sample the internal
state at block boundaries. Among q+1 boundaries two states agree, so
after aD ticks the outputs repeat every bD ticks with b positive and
a+b ≤ q.

If the target is periodic from the start, shift any comparison forward
by enough whole target cycles. The eventual period bD is then a period
from the start. The least period divides bD, so its odd part divides b.
Conversely an m-state counter supplies t modulo m. Together with level
d it determines t modulo P by the Chinese remainder theorem.

For example a three-beat output requires at least three states in this
model. It could come entirely from the observer's own counter. A measured
rhythm alone does not identify its physical origin.

[Lean](MemoryClock.lean) · `sh atlas/check-memory-clock.sh` ·
`sh atlas/check-tests.sh -p test_memory_clock.py`
