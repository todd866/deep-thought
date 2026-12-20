# An alternating record from a reversible update

The [two-clock model](BEAT_CLOCK.md) assumes a half-turn difference per tick. Here a scalar x in [0,1] represents a relative phase x/2 in turns. Apply the same rule at every update.

    f(x) = 1 − x²
    f⁻¹(y) = √(1 − y)

The rule has no tick index or parity input. It reverses the order on the interval and exchanges the endpoints. These features favour alternation by design. The update count still exists and the map is a toy model, with no derivation from oscillator physics.

## Capture

Two iterations give f(f(x)) = x − x(1−x)(1−x−x²). The unique interior fixed point is (√5−1)/2. Below it, the even iterates converge to 0. Above it, they converge to 1. The odd iterates approach the opposite endpoint by continuity. At the fixed point the signal never alternates.

The Lean proofs establish both even limits and finite entry into one of two bands, low [0,1/4] and high [9/10,1]. These bands give a readable bit before exact convergence. Initial conditions select which band appears on even updates. An external convention is needed to identify absolute parity.

## Two distinct error budgets

* **Dynamical disturbance.** Once in a band, every subsequent step swaps bands if the state remains in [0,1] and the update differs from f(x) by at most 3/80. The bound is sharp for these bands. At x = 1/4 the next nominal state is 15/16, exactly 3/80 above 9/10. A larger downward perturbation can miss the high band. Capture before disturbance is a separate assumption.
* **Readout error.** The true phase bands are [0,1/8] and [9/20,1/2] turns. Suppose the measured phase differs from the true phase by at most 2e turns around the circle. Guaranteed band identification is possible exactly when e < 13/160 turns. This is 29.25 degrees per sensor when each can independently err by e. At equality the two nearest endpoints can both read 23/80 turns. The bound allows arbitrary points in the bands.

## Hidden dynamics and reversibility

The noiseless update can drive an arbitrary hidden state h by a bijection Tₓ. Undo the scalar update first, then apply the inverse of Tₓ. The theorem `liftedInverse` proves this for any hidden state type. Separately, `feedback` permits arbitrary hidden dynamics feeding back into the scalar within the disturbance budget and proves persistent alternation. That second result does not require or guarantee invertibility.

For x close to 0 the distance to 0 shrinks from x to x² in a single update relative to the endpoint trajectory. The inverse has no uniform Lipschitz bound. Exact invertibility therefore coexists with arbitrarily large relative error amplification during reconstruction. No volume preservation, microscopic time-reversal symmetry or thermodynamic efficiency follows.

[Lean source](BeatCapture.lean) · [Numerical and rational controls](test_beat_capture.py)

Run `sh atlas/check-beat-capture.sh` and `python3 -B -m unittest atlas.test_beat_capture`.
