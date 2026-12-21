# A hidden phase response with bounded drift

[RingRotor.lean](RingRotor.lean) couples each site of the [reversible averaging chain](RING_BATH.md) to two real variables, speed m and unwrapped angle p. The same rule runs at every site and tick. It uses only the newly emitted detail, with no indexing into earlier history, reference profile or threshold.

    m′ = m + outgoing detail
    p′ = p + m′

Subtract m′ from p′ and subtract the newest detail from m′, then invert the chain step. This proves reversibility even for arbitrary input streams. For the response result the streams, speeds and angles start at zero. In this case the detail equals the drop in visible value at that site. Consequently speed plus visible value equals the original input x at every tick.

## Why the phase error stays small

Write A for neighbour averaging and H = I − A for half the neighbour difference. The visible field is Aᵗx. A small visible field only bounds the instantaneous speed error. Its sum could grow indefinitely. The special structure x = Hf gives an exact identity instead, site by site.

    p(t) = t x + A^(t+1) f − A f
    p(t+n) − p(t) − n x = A^(t+n+1) f − A^(t+1) f

Only two endpoint values remain. For a bounded seed of magnitude at most one and x = H^d seed, take f = H^(d−1) seed. The earlier decay estimate bounds both endpoints. After d ticks the visible magnitude is at most 2⁻ᵈ and the angle error over any later interval is at most 4·2⁻ᵈ half turns. This bound concerns displacement over an interval. It does not require the angle at the start of the interval to be zero.

## An arbitrary pattern of responses

The hiddenRotors theorem selects a common starting position beyond the reach of any predetermined schedule of finitely many nonnegative sensors per early tick. Alternating blocks of length d+1 encode arbitrary bits. At each block start x equals the bit. A zero gives near-zero displacement and a one gives nearly n half turns over n ticks. Taking angles modulo a turn produces a nearly stationary or nearly alternating response. For d = 8 the visible magnitude after eight ticks is at most 0.703125° and the displacement error is at most 2.8125° regardless of interval length.

The bound depends on the prepared spatial correlations and exact dynamics. The bias theorem shows that offsetting initial speed by v leaves the entire chain unchanged but shifts the unwrapped angle by t v. This is an autonomous, one-way coupling with an engineered integrator. It supplies no feedback, spontaneous code formation, noise correction or energy bound for the added variables. The tick is given. The infinite chain and archive are idealisations.

## Checks

Run `sh atlas/check-ring-rotor.sh` for Lean and the axiom audit. Run `python3 -B atlas/check_ring_rotor.py` for exact dyadic simulation of all four-bit words at d = 3, 8 and 12 through tick 160, including 107,456 interval checks.
