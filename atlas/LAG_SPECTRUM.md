# Reading magnitudes without a timing reference

Use the same signed triples and trailing silence as in [the fixed lag experiment](LAG_BAND.md). Each detector has a threshold t ≥ 0. On receiving y, it adds max(y−t, 0) to a running sum. A step can be reversed if y remains available. The detector needs neither an index nor a reset schedule.

Each triple (−x, 0, x) contributes exactly max(|x|−t, 0). Trailing zeros contribute nothing. The final curve S(t) therefore ignores signs, permutations and extra zeros. With known input count it identifies the sorted list of magnitudes.

## Reading a rank

For the k largest magnitudes, their sum equals the minimum of k t + S(t) over nonnegative thresholds. Every threshold gives an upper bound since each chosen magnitude is at most t plus its excess. A threshold between ranks k and k+1 attains equality. For k = 0 choose the maximum level, and for k at least the list length choose zero.

A finite grid works if it contains zero and every allowed magnitude. With absolute readout error at most ε at each threshold, minimising the noisy expression changes the sum by at most ε. Subtract consecutive minima to recover a ranked magnitude within 2ε, independently of the input count. This assumes exact accumulation. The number of detectors or replays depends on the grid.

## Why the factor two is sharp

Compare magnitudes (8ε, 2ε) and (6ε, 6ε). Their curves differ by at most 2ε everywhere. Their midpoint can be reported for either pair. The smaller magnitudes differ by 4ε, forcing worst-case error at least 2ε for any decoder. For amplitudes bounded by one take 0 < ε ≤ 1/8. A restricted alphabet might exclude this pair.

For example, with ε = 0.01, the pairs (0.08, 0.02) and (0.06, 0.06) force error 0.02. A grid of hundredths attains that guarantee for any list of hundredths in [0,1]. With four inputs and 798 trailing zeros, every fixed linear detector in the previous experiment can report zero within the same error tolerance. Threshold detectors use nonlinear operations and can accumulate a state as large as the input count. Detector cost and dynamic range are unequal.

[Lean proofs](LagSpectrum.lean) cover the per-step inverse, triple identity, sorted prefix bounds, stability, noisy minimum, rank reconstruction and the lower bound. Run `sh atlas/check-lag-spectrum.sh` and `python3 -B -m unittest atlas.test_lag_spectrum atlas.test_lag_band`. The [enumeration](test_lag_spectrum.py) covers 625 histories and 32 endpoint error patterns per history.
