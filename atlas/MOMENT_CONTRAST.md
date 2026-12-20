# Same population, different signal geometry

Take six sites, assign three a positive sign and three a negative sign,
and encode x as (x,x,x,−x,−x,−x). The ordinary mean is zero. The signed
mean recovers x. Adding the same offset to every site leaves that signed
mean exactly unchanged.

[Lean](MomentContrast.lean) compares this design with the
[ordinary population](MOMENT_POPULATION.md) for the same minimum signal
0.1, per-step squared error budget 0.04 and site readout error 0.5.

| Organisation | Common internal offset allowance | Minimum size |
| --- | --- | ---: |
| Ordinary mean | 0.02 | 11 |
| Balanced contrast | Arbitrarily large | 6 |

At six sites the ordinary code can fail even with access to every site's
entire measured history. One timed signed mean suffices for the balanced
code. The contrast criterion permits the common offset in the observation
as well. The change involves both encoding and feedback. Merely subtracting
two groups carrying the same signal would cancel the signal too.

## Exact model

Let p be a known vector of signs. Multiply by p before applying the
ordinary coupling and again afterwards. This conjugation preserves the
signal dynamics in signed coordinates. The new signal is the mean of pᵢvᵢ.
Allow arbitrary disturbances with zero signed mean, plus a residual with
sum of squares at most B per update. Readout errors can likewise have a
zero-signed-mean component plus a residual bounded by η per site.

For 0 < σ ≤ η ≤ 1, write g(x) = x(1−x)/(1+x). The exact condition is

    B < N min(g(σ),g(η))².

The residual projects to at most √(B/N) in the signal direction. A
disturbance parallel to p attains the bound and reproduces the scalar
worst case. A balanced p rejects arbitrary common offsets because its
entries sum to zero. Interference parallel to p remains dangerous.

The hardware assumptions matter. This uses exact sign coordination,
linear readout, no clipping and a fixed total residual budget. A real
system can saturate under common interference. The result is about a
designed code and supplies no mechanism for spontaneous specialisation.

Run `sh atlas/check-moment-contrast.sh` from the repository root.
