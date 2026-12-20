# When can memory be programmed?

[ChainMemory in nine-fourths](https://github.com/todd866/nine-fourths/blob/a82a4cff24d43e6bcace8ee79a7004e656cc71c9/lean/mathlib/Unification/ChainMemory.lean)
studies a stationary reversible chain. At a fixed current reading, the
past and future indicators for the same event have conditional covariance
equal to the variance of the microscopic forecast. This is a test for
predictive memory. Detailed balance there differs from injectivity here.

## Choosing a future response

[PulseProgram.lean](PulseProgram.lean) treats a program as a word of
control pulses. Concatenation acts by composition and the empty word by
identity. This is the one-object category of words acting on states.
An ordinary state machine gives the same description.

Suppose H distinct starting states are allowed. For each of P desired
responses, one fixed word must work from all H starts. A response can be
a whole function from later probes to answers. If each pulse acts
injectively on memory, at least **P × H** states are necessary. Each word
preserves H distinctions, and different responses have disjoint fibres.
The bound is sharp with unrestricted pulse types and a blank register.
Swap the blank label with the requested label and keep the history.

For example, four binary probes admit 16 complete answer tables. Selecting
any table across eight prior states requires at least 128 states. If every
internal state is an allowed start, even two distinct guaranteed responses
are impossible in a finite reversible machine. An initialised register,
access to the old state, or an external store changes the question.

This counts distinguishable states, not spatial dimensions. The construction
assumes access to each swap. It does not derive control from hysteresis,
prove universal computation, or implement a physical oscillator.

## A periodic drive without selectable pulses

[ReversibleBlock.lean](ReversibleBlock.lean) gives a complementary test.
A deterministic observer sees only phase modulo D > 0. Each phase acts
injectively on q memory states. The first repeated block can be unwound
to the start. The output therefore repeats from tick zero with some period
bD for 1 ≤ b ≤ q. For least output period P, a counter advanced on clock
wrap achieves the [general minimum](BLOCK_MEMORY.md) P / gcd(P,D).

A pulse at tick zero followed by silence through tick N is possible
exactly when N < qD. Repeat the pulse every qD ticks to attain the bound.
A two-state irreversible reset can instead produce silence forever.
A finite observation window cannot exclude recurrence without a bound
on memory and clock period. This model assumes a tick and periodic input.

Run `sh atlas/check-pulse-program.sh`, `sh atlas/check-reversible-block.sh`
and `sh atlas/check-tests.sh -p test_reversible_block.py`.
