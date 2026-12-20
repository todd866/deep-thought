# A changing state with a permanently silent record

In the [autonomous chain](MOMENT_CASCADE.md), fix any positive finite
number d of geometric moment sensors and hold the boundary source at zero.

[Lean](MomentTrace.lean) proves in `silent` that **every nonzero assignment
of initial amplitudes in [−1,1] from index d onwards** can be completed by
choosing the first d amplitudes in the same bounds so that

* all d readings are exactly zero at every real time, and
* the full state is different at every pair of distinct times.

The stationary zero chain gives the very same readings. There is no
measurement error, sampling interval or finite observation horizon here.

## Why waiting cannot help these sensors

Write q = 25⁻⁽ᵐ⁺¹⁾ for sensor m and Mₘ(t) = ∑ qʲ uⱼ(t). With known
constant source b, the `response` theorem gives

    Mₘ(t) = B + exp((q−1)t) (Mₘ(0)−B),    B = b/(1−q).

A shift down the chain multiplies a geometric sensor's weights by q.
The proof sums the exact solution by an absolutely convergent Cauchy
product. Since the exponential never vanishes, two initial states agree
on this sensor at any one finite time exactly when they agree for all
time. The [free tail](MOMENT_FREEDOM.md) therefore survives continuous
observation. The same argument works for every target admitting a free
tail, including nonconstant readouts.

For a nonstationary initial state, let j be the first site differing from
the source. Its deviation evolves as exp(−t)(aⱼ−b). This strictly monotone
coordinate proves that the internal trajectory never repeats. A direct
sensor there would distinguish times.

For example, with d = 1 take a₀ = 1/25, a₁ = −1 and all later amplitudes
zero. The geometric sum cancels exactly while site zero decays as
exp(−t)/25.

This is a property of the chosen observation maps and dynamics. An
observer can change the experiment by measuring different coordinates
or intervening. The equations already contain a time parameter. What
the proof separates is change in state from change in the chosen record.

Run `sh atlas/check-moment-trace.sh` from the repository root.
