# Narrow frequency bands and a fragile forecast

The [advance hint construction](HORIZON_HINTS.md) used exponentially
separated rates and forecast times. Both **ratios** can instead be
arbitrarily close to one. The absolute waiting time still grows
exponentially with the number of oscillators.

For n independent unit phases, indices 0 through n−1 and positive
integer L, choose angular frequencies and forecast times

    ωᵢ = 2πL + π/(2·8ⁱ)
    Tⱼ = 4L·8ⁿ + 8ʲ.

Both maximum-to-minimum ratios are below 1 + 1/(4L). Expanding ωᵢTⱼ
gives the original angle π·8ʲ/(2·8ⁱ) plus a whole number of turns.
Consequently every future cosine at these samples agrees for every
starting configuration. The intervening trajectories can differ.

With all present cosines available and a worst-case total squared
error budget from 0.04 inclusive to 1 exclusive, m possible hints and
k extra continuous readings suffice exactly when mk ≥ n.

## A small change makes every missing sign matter

Fix the last time T = Tₙ₋₁. In the original schedule one extra reading
is sufficient for this known horizon. All but the last oscillator make
whole turns. The last makes a quarter-turn modulo whole turns.

Increase every rate except the last by the same amount

    δ = π/(2T) < π/(8L·8ⁿ).

Now each formerly whole-turn oscillator gains exactly a quarter-turn.
The optimal worst-case squared error is n−k, even with the new rates
known and the continuous observer redesigned. To keep error below one,
all n additional real readings are necessary.

The shift is small in rate and large in accumulated phase. This is a
specific coordinated perturbation, not a claim about typical noise.
It also does not establish that every efficient schedule is fragile.

[Lean proof](TightBand.lean) checked by `sh atlas/check-tight-band.sh`.
Run `sh atlas/check-tests.sh -p test_tight_band.py` for exact rational
checks in units of π.
