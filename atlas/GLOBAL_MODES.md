# What if the sensors cover the entire periodic box?

Consider the [smooth Euler shear](FLUID_PROBE.md) with transverse field
Re(exp(ix−itV(y)) b(y)). The first transverse x harmonic averaged over y
has complex amplitude f(t) = average of b(y) exp(−itV(y)). The observer
keeps both quadratures. The normalisation is twice the complex Fourier
coefficient. The following conclusions concern this class of flows.

## Bounded drift makes prediction uniformly continuous

For two candidate records take f to be their difference. Bound both
speeds |V| by M and the sum of mean |b| by A. Suppose |f| ≤ ε on [0,1].
For any positive integer n ≥ M take samples at j/n. Set z = exp(−iV/n).
Then |z−1| ≤ M/n. Write z^(2n) as the binomial expansion of
(1+(z−1))^(2n). After integration, the jth power of z−1 gives the jth
forward difference at zero. Through j=n its magnitude is ≤ 2^j ε by
the sample bound. Above n it is ≤ A(M/n)^(n+1). Therefore

    |f(2)| ≤ 4^n [2^n ε + A(M/n)^(n+1)].

First make the second term small with n, then decrease ε. This excludes
an order-one split as ε tends to zero for fixed M and A. [GlobalModes.lean](GlobalModes.lean)
checks the finite difference, expansion and budget steps.
[Exact tests](test_global_modes.py) use two rational points on the unit circle.

## Every finite velocity moment can remain bounded without this guarantee

Fix an integer spatial cutoff K ≥ 1. Let g be a real smooth pulse supported
in (1,3) with g(2)=1 and g(t) = ∫ F(v) exp(−itv) dv/(2π).
Use the even probability density ρ proportional to
√(|F(v)|²+exp(−v²)). It has moments of every order. Map uniform y on
(0,2π) to v by its quantile function. For smooth even cutoffs 0 ≤ χ,ψ ≤ 1
equal to one near zero, compactly supported with ψ=1 on the support of χ,
put

    V = v ψ(v/R),       b = χ(v/R) F(v)/(2πρ(v)).

Both fields vanish near the periodic seam for every finite R. The drift
has mean zero. Transverse amplitude is uniformly bounded and every
fixed finite spatial Lᵖ norm is bounded independently of R. The peak
drift grows. Replace y in both profiles by (K+1)y modulo 2π. This
preserves their averages and removes all nonzero y harmonics within
the cutoff. Hence the only transverse modes visible there are the
conjugate first pair. The complex amplitude differs from g uniformly
by at most ∫ |1−χ(v/R)| |F(v)| dv/(2π), tending to zero.

Opposite signs have identical pointwise energy. Their whole-box low
modes become indistinguishable on [0,1] but the amplitudes at 2 tend
to ±1. This uses a sequence of smooth flows with increasingly large
drift and gradients. Each fixed member has an analytic trace. It does
not establish a breakdown for bounded-speed turbulence. The continuum
construction is on paper.
