# A single wrap signal can replace an arbitrarily large independent counter

Suppose all registrations are identical. The reader sees a repeating clock of period p and the state of a separate reversible memory. Both start in known states. The task is to recover the number of registrations, including zero, up to a fixed horizon. The [phase archive](PHASE_ARCHIVE.md) let the writer see the phase. What if the writer sees less than the reader?

For a 60-phase clock an autonomous reversible writer with at most six states always repeats its starting state at tick 60. Each possible cycle length divides 60. Seven states suffice by cycling independently modulo seven. A **two-state** writer toggled only on the clock's wrap can distinguish ticks 0 through 119. The writer gets a binary indication at each step, asserted once per lap. The phase source, timing and signal delivery are supplied resources.

## Exact tradeoff

Let the memory contain m states. The transition at t can depend on t modulo d, where d divides p. Write p = d b. Each transition permutes the memory. The case d = 1 describes a fixed autonomous permutation.

Compose one block of d steps. The starting state lies on a cycle of some length r between one and m under this permutation. A joint return requires a whole number of clock laps and a whole number of memory cycles in blocks. The first collision is at

    D = d lcm(b,r) = p r / gcd(b,r).

Any earlier collision would cancel backwards to an earlier joint return, since the two observation times have the same phase and each intervening step is invertible. All ages from zero through D−1 are distinguishable. Every choice of r is realised by advancing a dial once per d steps, with unused states left fixed if necessary.

The full p m distinct observations are attained exactly when the block orbit uses all m states and m is coprime to b. For p = 243 and m = 3, a three-cycle driven only by a proper divisor phase repeats jointly after 243 steps. A two-cycle in the same memory can extend this to 486. An actual wrap signal reaches 729. Here the prime factors tell us which cycles add independent timing information.

## No uniform bound on the memory penalty

Pick any positive budget B and set p = B!. Every possible autonomous memory period up to B divides p. Thus even identifying all ages through the first wrap needs more than B autonomous reversible states. The binary wrap-controlled toggle still suffices. The advantage concerns **additional memory**, with the same potentially very large clock available to the reader in both cases. No conclusion about total apparatus size or heat follows.

This is a reversible finite-state counting result. An irreversible transient, an external launch counter, an input that varies with time, or a writer that can inspect past signals changes the model. Novelty is unassessed.

## Verification

Run `atlas/check-blind-writer.sh` for the [Lean proof](BlindWriter.lean) and `python3 -B atlas/test_blind_writer.py` for the [tests](test_blind_writer.py). Gemini drafted the enumeration of every schedule of d permutations for d = 1, 2, 3 and one to four states, with compatible clock periods through 12. Additional cases check the 60- and 243-phase examples.

[Timing uncertainty](JITTER_WIDTH.md) shows how one tick of jitter can defeat the wrap signal and gives a sharp repair under explicit assumptions.
