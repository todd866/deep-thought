# An internal pulse source for the reversible clock

The [programmable clock](LAP_PROGRAM.md) previously received a binary signal at each step. Here a single fixed permutation acts on a two-sided binary tape, a clock and a register. The future tape supplies its first bit, the writer applies the corresponding permutation, and that bit moves to the past tape. To reverse a step, read the newest past bit, undo its permutation and put it back at the front of the future. This works on arbitrary binary tapes. Valid pulse spacing is required for the clock guarantee.

[Lean](LapSource.lean) proves that any finite list of instructions encoded at the front of the tape executes exactly the same register program as before, for arbitrary tape contents on both sides of that list. With odd width w and involution gates, each 2w ticks executes one instruction. Every completed lap leaves its bits in the past. This construction internalises program delivery. It still assumes a discrete update and a prepared initial condition.

## A periodic display with no return of the whole

For width three choose offset one on laps numbered 1, 2, 4, 8, … and zero elsewhere. The increasingly long gaps make this input sequence non-eventually-periodic. A repeating binary tail would also repeat after a multiple of six ticks, which would make the aligned offsets eventually periodic. If the autonomous whole ever returned, determinism would force such a tail. Yet its displayed lap label cycles exactly. This example uses an infinite tape. A permutation on a finite state space always returns.

## How much does a finite source cost?

A deterministic source able to emit every n-instruction program from some choice of initial state needs at least wⁿ states, even if only a single pass is requested. The Lean lemma `source_floor` gives the counting step for a surjective map from source states to offset words. In this encoding each aligned bit stream determines its word because the first high tick in each lap gives the offset.

A sharper question has an exact answer on paper. Require each of the wⁿ words to repeat forever, with n,w positive. Count states of the binary source alone, including all intermediate tick phases. It need not display a lap boundary. The minimum is

    2w × (wⁿ − (w−1)ⁿ).

For w = 3 and n = 4 there are 81 programs. A source that stores each word with its six tick phases uses 486 states. Sharing shifted histories reduces this to **390**.

**Proof.** Regard the 2wn bits as a circle. Each pulse starts after at least one quiet tick, so the set of rising edges recovers all pulse starts. Every tick rotation of every word must occur as a future stream. Distinct future streams require distinct source states. Conversely the set of all these streams with one-bit rotation is a permutation realising them.

Subtract the smallest offset from every entry of the word and compensate by rotating the circle. Cyclic shifts by whole laps only reorder the entries. Thus every stream can be written as a normalized word containing at least one zero, rotated by a phase from 0 through 2w−1.

To prove uniqueness, reduce the rising-edge positions modulo 2w. One occupied residue is the origin from which all the others lie at forward distances 0 through w−1. Two distinct occupied origins cannot both work because their two forward distances sum to 2w. This identifies the phase, and undoing it gives the aligned word. There are wⁿ − (w−1)ⁿ normalized words and 2w phases. The proof counts words of smaller fundamental period correctly because repeated rotations that give the same word contribute only once.

The repeated-word formula does not assert optimality for single-pass programs, nor for a joint clock and source that share internal state.

Run [the Lean check](check-lap-source.sh) and `python3 -B -m unittest atlas.test_lap_source`. [The simulations](test_lap_source.py) enumerate rotations for widths and word lengths 1 through 5 and check 567 forward and backward runs of the three-offset clock on cyclic tapes.

[The counter-driven clock](SWEEP_CLOCK.md) replaces the prepared tape with two unbounded counters and a direction bit.
