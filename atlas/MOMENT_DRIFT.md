# When waiting cannot rescue a weak signal

The [exact amplifier](MOMENT_COMMIT.md) can distinguish arbitrarily weak
nonzero inputs given enough time and readout error below 1/2. Introduce
a second error source. For F(x) = 2x/(1+|x|), assume

    σ ≤ |u₀| ≤ 1
    |uₙ₊₁ − F(uₙ)| ≤ ρ
    |yₙ − uₙ| ≤ η

Here 0 < σ ≤ 1, ρ ≥ 0 and 0 ≤ η ≤ 1. Internal and readout errors may be
adversarial, persistent and correlated. Later states need not be clipped.
The task is to decide the sign of u₀ for every allowed history.

## Sharp criterion

[Lean](MomentDrift.lean) proves that even a decoder with the entire
infinite observation sequence succeeds exactly when

    η < σ   or   ρ < min(g(σ), g(η)),
    where g(x) = F(x) − x = x(1−x)/(1+x) for x ≥ 0.

Whenever the task is possible, one reading at a common finite deadline
suffices. If η < σ, use the first reading. Otherwise put
m = min(g(σ),g(η)). Any integer N with σ + N(m−ρ) > η suffices.
This bound on the deadline can be conservative.

For example, let σ = 0.1 and η = 0.5. The critical internal error is
9/110, about 0.0818. At ρ = 0.05 the bound gives N = 13. At ρ = 9/110
the two states ±0.1 can stay fixed forever and both report zero.

## Why the endpoints decide

Between σ and η the gain is at least the smaller endpoint gain. Below
the critical error the state advances by at least m−ρ per step until
crossing the readout threshold. Monotonicity of F then keeps it beyond
that threshold. Odd symmetry gives the corresponding negative result.

At or above the critical error, choose the endpoint with smaller gain.
An allowed internal error exactly cancels its drift. Opposite signs can
then produce the identical zero trace. In particular, for every positive
pair of error budgets some nonzero inputs remain ambiguous forever.

This is a worst-case result for one scalar update law. It does not
predict the behaviour of independent stochastic fluctuations or establish
a physical noise floor for biological oscillators.

Run `sh atlas/check-moment-drift.sh` from the repository root.
