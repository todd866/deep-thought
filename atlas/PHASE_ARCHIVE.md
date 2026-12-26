# How much history must a repeating clock store?

The [reusable detector](CLOCK_ECHO.md) can restore a message and leave event parity behind. To preserve a whole history we must specify what can change from one registration to the next.

Suppose a phase display starts at zero and advances by one per registration modulo p, with p positive. An archive starts prepared. A reader receives the current phase and the archive state, and must recover both the length and the complete word at any stopping point from zero through N. There are q possible symbols at each registration. Every word is allowed. No independent length, timestamp or stopping signal is supplied.

**The exact minimum number of archive states is**

    C(N) = q^N + q^(N−p) + q^(N−2p) + …   (stop before negative exponents).

The phase display is available separately. For p = 243 and N = 1,000 the phase at the horizon is 28. It could also mean 28, 271, 514 or 757 events.

| What the reader must recover | Minimum archive |
|---|---|
| Number of identical events | Five states, or three bits |
| Exact arbitrary binary history and length | 1,001 bits |

In the second row the exact count is 2^1000 + 2^757 + 2^514 + 2^271 + 2^28. The one extra bit is a whole-register rounding effect. It does not label five laps by itself. Shorter words leave space to encode their lengths jointly with their contents.

For binary histories before the first wrap exactly N bits suffice. Once N reaches p, exactly N+1 bits are necessary and sufficient, however many times the phase repeats. For identical events the state count is ⌊N/p⌋+1. A longer phase period can reduce that count substantially. We do not charge the p states of the supplied display to the archive.

## Why the bound is attainable reversibly

All histories ending at phase N mod p must have distinct archive states. Counting their lengths gives the sum above. Its recurrence starts at C(0) = 1 and multiplies by q at each new registration, adding one whenever the new phase is zero. This is nondecreasing, so the final phase suffices for the lower bound.

Start with rank zero. To append digit x in 0,…,q−1, multiply the rank by q, add x, and add one more if the new phase is zero. The extra unit reserves rank zero for the empty history. Given the phase, a decoder can undo the offset and extract the newest symbol by division with remainder. For q = 1 it simply counts wraps.

For each current phase and fixed symbol, the rank update is injective on natural numbers. Keep its transitions inside the archive range and match unused inputs to unused outputs bijectively. This completes each update to a permutation. Naive modular reduction can merge states. For q = 2, p = 2 and N = 1, doubling modulo two maps both states to zero.

The finite guarantee ends at N. Reversibility is conditional on the input symbol, and no memory is provided here for the source or for resetting the archive. The phase must track registrations. A relay sampled only at full returns has effective period one for this purpose. Arbitrary binary payloads are an additional input assumption, since a deterministic sequence of clock marks alone cannot supply every binary word.

## Checks

[Lean](PhaseArchive.lean) verifies the recurrence via a finite set of histories, the lower bound, permutation construction, binary threshold and identical-event count. The displayed sum is the recurrence expanded on paper. Run `atlas/check-phase-archive.sh`.

[Tests](test_phase_archive.py) enumerate alphabet sizes 1–3, periods 1–9 and horizons 0–7. They check every word, the permutation completions and counterexamples to modular reduction. Gemini drafted these checks. Additional boundary cases cover 1,000 events and the first wrap. Run `python3 -B atlas/test_phase_archive.py`.

[When only the reader sees the phase](BLIND_WRITER.md) gives the exact cost of restricting a reversible writer to a shorter repeating signal for identical events.
