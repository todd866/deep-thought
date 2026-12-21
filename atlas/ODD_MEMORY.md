# What part of a clock must the reader supply?

For the prepared [odd wave](ODD_SPECTRUM.md), write the desired period as
m = q·2ᵇ with q odd. The exact minimum internal memory is **2ᵇ states**.
A 1,001-step clock needs one state, a 24-step clock needs eight, and a
1,024-step clock needs 1,024. This measures the missing phase information
relative to a particular driver. It says nothing about a universal preference for odd primes.

At every actual step a finite frame suffices to determine the input
letter. There need be no fixed depth. The memory update and output are
fixed deterministic functions of letter and memory. Updates may forget.
After any finite warm-up, start reading at an unknown step. The reader
may use a different finite window at every start. Its observed word must
uniquely determine the start modulo m among all eligible starts.
Only the driven machine's states are charged. The final decoder, waiting
time and sensor depth are free. No external timestamp is supplied.

## Why waiting cannot substitute for the missing states

Choose a finite input word occurring after warm-up that minimises the
number of distinct pairs (memory state, phase modulo 2ᵇ) at its occurrences.
Such a word exists by well-ordering. Every longer observed input word
extending it retains the entire set of pairs. A proper subset would
contradict minimality.

At a particular occurrence, extend the word long enough for the output
decoder to finish. If two phases shared that occurrence's memory state,
both would still be possible on the extension. The same memory and input
produce identical outputs, contradicting decoding. This applies to each
pair. Meanwhile the word repeats at all multiples of an odd step from
its original position by [local recurrence](LOCAL_RETURN.md). These
copies visit every residue modulo 2ᵇ. Each needs a distinct memory state.

For equality read the odd residue locally and increment a reversible
counter modulo 2ᵇ. Together they determine the desired phase immediately.
The [binary odometer](MEMORY_CLOCK.md) gives a complementary example
with different assumptions. Here the output itself need never be periodic.

## Why finite decoding matters

Take the letter at t to be the exponent of 3 in t+1. This is locally
readable using one more power of 3 than divides t+1. Two distinct starts
separated by h have different infinite futures. Pick a power of 3 larger
than h and wait until the earlier shifted argument is divisible by it.
The later one cannot be. Thus a whole infinite future identifies the
start, even with one state. No finite prefix can certify even parity
with that one state. This example is a paper argument with finite checks.

[Lean](OddMemory.lean) proves the adaptive lower bound, its fixed-window
corollary and the attaining construction. [Checker](check-odd-memory.sh)
and [finite tests](test_odd_memory.py).
