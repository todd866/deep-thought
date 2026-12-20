# A two-state reference can outperform an exact clock

The [indexed readout](PHASE_FREQUENCY.md) assumes an observer knows the tick. Here the observer joins a running system at an unknown nonnegative integer tick k. The initial signal z is either +1 or −1. Its observed value is z(−1)ᵏ. A reference oscillator that started at zero displays kα modulo one turn, with known irrational α.

## Exact readings

Every tick has a distinct reference phase. The existence proof `exactClock` uses a set-theoretic inverse to recover k, then removes the alternating sign. This assumes exact real arithmetic and gives no finite-precision algorithm.

## Arbitrarily small clock errors

The odd ticks come arbitrarily close to the starting reference phase because 2α is irrational. Compare a positive start at tick zero with a negative start at such an odd tick. The signals match. The reference readings are as close as desired.

The stronger theorem `wholeTrace` shows these signals agree at **every subsequent tick**, while the two clock traces stay within the same tolerance forever. A fixed unknown phase offset on one trace can make the two records identical. No amount of waiting resolves that worst case. Independent zero-mean errors are a different noise model.

For a single reading, `noisy` proves that under any positive bounded clock-error allowance every decoder has worst-case absolute error at least one. Even at zero noise, `continuousLimit` obtains the same bound if the decoder is continuous in the clock phase at signal +1. The constant zero estimate attains it. These bounds allow unbounded starting ticks. A finite horizon leaves finitely many distinct phases with positive minimum separation.

## A reference matched to the task

Use a second sign that starts at +1 and flips each tick. Multiplying the two signs gives z. With an exact signal and additive error on this second sign, the output error equals the reference error in magnitude (`matchedError`). The two-state reference cannot identify the tick, yet it preserves exactly the distinction this task needs.

The model assumes a shared update step and initial alignment. It does not derive the appearance of a physical clock or a mechanism for maintaining synchrony.

[Lean proofs](ReferenceClock.lean) · [Numerical controls](test_reference_clock.py)

Run `sh atlas/check-reference-clock.sh` and `python3 -B -m unittest atlas.test_reference_clock`.
