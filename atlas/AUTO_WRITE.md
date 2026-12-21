# The price of ending a write

The [fold memory](FOLD_WRITE.md) holds the bit x < a on a cycle of N
phases, with 0 < 2a ≤ N. Attach a timer with state q, update F and
binary readout P. Each joint step advances q and applies the open rule
when P(q) is true, the closed rule otherwise. The joint update is
bijective whenever F is. No commands arrive after preparation.

## A finite pulse and its cost

Suppose the timer emits a open commands followed by h closed ones,
both positive. Starting anywhere in the smaller sector, the memory
reads false after the pulse and remains false for at least h more
updates. The timer uses at least a+h states if its update is injective.
A ring of that size with its first a positions open attains the bound.
This is the cost of the specified command block in an independent timer.
Other devices might produce the same output using different commands.

Two occurrences of this block cannot overlap. If the second begins
i steps later, compare its command at offset max(a−i,0) with the
command of the first block at that same instant. The second demands open
while the first demands closed. A repeated timer state before the end
would imply such an overlap by cancelling the common reversible prefix.

Consequently under any invariant probability law the chance of starting
the block at a sampled instant is at most 1/(a+h). The Lean proof sums
indicators over one window. On the minimal ring only phase zero is a
successful start, attaining the bound with uniform sampling.

## A permanent write

Every true reading in a finite injective system recurs after arbitrarily
long delays. This applies to the entire timer and memory together.
A long stable record alone does not certify permanence.

For a contrasting construction let q range over all integers. Advance
q by one and open the gate exactly for 0 ≤ q < a. From q = 0 the bit
changes by step a and stays false forever. The joint evolution is still
bijective. The timer carries an unbounded coordinate and preparation
locates the pulse. The example assumes ordered steps and a chosen
initial condition. It does not generate either spontaneously.

An invariant probability law assigns zero weight to any measurable
set of starts where a true reading becomes permanently false by a fixed
deadline. Sample at multiples of that deadline. The starts must emit
one true and arbitrarily many false readings, so the frequency bound
goes to zero. This conclusion applies even in infinite systems.
It allows persistent stored values, exceptional trajectories and long
finite holds. The integer translation itself admits no uniform probability
on the integers.

[Lean proofs](AutoWrite.lean) and [tests](test_auto_write.py).
Run `atlas/check-auto-write.sh` and `python3 -B -m unittest atlas.test_auto_write`.
