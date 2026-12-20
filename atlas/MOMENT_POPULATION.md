# When a larger population buys a reliable decision

[Lean](MomentPopulation.lean) extends the [scalar amplifier](MOMENT_DRIFT.md)
to N coupled real-valued sites. The task is to recover the sign of the
initial mean, whose magnitude lies in [σ,1], with 0 < σ ≤ 1.

The deterministic update has two requirements. It sends the mean m to
F(m) = 2m/(1+|m|), and it maps a uniform state to a uniform state.
One family updates site i to F(m) + λ(vᵢ−m). The factor λ can suppress,
preserve, reverse or amplify differences without affecting the criterion.
Only the initial mean is bounded in this model.

At each step the additive disturbance consists of a common offset of
magnitude at most β plus a vector e with ∑ eᵢ² ≤ B. Each measured site
has readout error at most η. All errors may be correlated and adversarial.
Assume β,B ≥ 0 and 0 ≤ η ≤ 1.

## Exact population threshold

When η < σ the initial mean already suffices. Otherwise write

    g(x) = x(1−x)/(1+x)
    m* = min(g(σ), g(η)).

Reliable recovery is possible exactly when

    β < m*    and    N (m* − β)² > B.

Whenever possible, a single population mean at a predetermined step
suffices. When impossible, even the complete history of every measured
site cannot guarantee the answer.

For σ = 0.1, η = 0.5, β = 0.02 and B = 0.04, Lean proves the exact
cutoff N ≥ 11 for every coupling satisfying the two requirements.
Ten sites can stall in opposite uniform states with identical readings.

## Where the size advantage comes from

The variance identity bounds the residual mean error by √(B/N).
Uniform disturbances attain the bound. Every scalar error up to
β + √(B/N) can be realised on the uniform population, so observing
individual deviations cannot rescue the worst case.

Holding total squared disturbance fixed is decisive. If B grows in
proportion to N the size advantage disappears. No population size can
overcome a common offset budget at or above m* when σ ≤ η. The result
assumes collective feedback and does not derive its emergence or
establish an empirical population threshold in biology.

Run `sh atlas/check-moment-population.sh` from the repository root.
