# How many timing bits survive noise?

For the [equal-action paths](TIMING_CODE.md), give an observer every coded
mode continuously. Assume a uniform absolute error bound r in weighted turns.
The number of guaranteed bits is exactly the number of indices k ≥ 0 with

    r < 2^(-K-2k-5).

K is the starting cutoff. Every positive r leaves only a finite prefix.
At K = 0, noise 1/32 hides everything in the worst case. At 1/128 the
first bit becomes readable, and at 1/512 the first two are readable.
Once the first bit is readable each fourfold reduction buys one more bit.

## What is being measured?

For j = K+2k+1, subtract the known straight trajectory from the unwrapped
phase in turns and multiply by 2^(-j). The result is a signed tent with
peak 2^(-j)/16. The sign at the midpoint recovers every bit whose peak
exceeds r. At equality, zero lies within tolerance of either sign.

Keep the exact readable traces and replace every weaker trace with zero.
This single continuous record fits precisely all extensions of that prefix.
Thus access to the entire history gives no extra guaranteed bits over
midpoint sampling. Individual observations may reveal more.

The factor four follows from the specified gain halving each mode and
encoding on alternate modes. This is a worst-case sensor result. Independent
random noise, other gains, wrapped phase and direct event detectors require
separate analysis. No thermal or universal physical limit is assumed.

[Lean](TimingNoise.lean) connects the sensor to the angular path in
`fromWave`, proves the sharp boundary in `overlap`, the fourfold rule in
`oneMore` and the shared witness in `commonRecord`. Run
`sh atlas/check-timing-noise.sh` and `python3 -B -m unittest atlas.test_timing_noise`.
