# When one timed reset beats a whole bank of fixed detectors

Encode k real numbers in [−1,1] by sending each x as (−x, 0, x), followed after all triples by 2m zeros. Every detector starts at zero and updates by multiplying its state by r and adding the current input. Only its final state is reported.

**Fixed settings.** Even if we inspect every r in [−1,1], the largest absolute reading is at most k/(m+1). Each triple contributes (1−r²)x at its end. Subsequent triples attenuate that contribution or preserve its magnitude. The trailing silence supplies the factor r^(2m). With t = r², the geometric sum gives (m+1)t^m(1−t) ≤ 1−t^(m+1) ≤ 1.

**One timed reset.** Use r = 1 except at the last sample of the chosen triple, where r = 0. That tick discards the previous state and loads x. Later triples sum to zero. The final reading equals x exactly. The zero-based reset index 3i+2 depends only on the requested coordinate i. Lean models this reset by integrating the suffix. The test implements the streaming switch directly.

**Example.** With k = 4 and m = 399, all fixed readings have magnitude at most 0.01. Under absolute final readout errors up to 0.01 the entire reported curve can be zero for every input. Every deterministic decoder must then miss some chosen coordinate by at least 1 in the worst case, and returning zero attains 1. The timed reading has error at most 0.01 under the same error model.

This separation costs 3k+2m ticks and advance knowledge of the sample boundaries. Reading another coordinate requires replay or another detector. The proof allows adversarial readout errors and assumes exact internal updates. It says nothing about independent noise averaged over trials, intermediate observations, or whether a physical system supplies the timing signal.

[Lean source](LagBand.lean) · [Streaming test](test_lag_band.py)

Run `sh atlas/check-lag-band.sh` and `python3 -B -m unittest atlas.test_lag_band`.
