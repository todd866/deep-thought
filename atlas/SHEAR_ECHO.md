# A closed fluid with a hidden sequence of future readings

The [open-channel example](SHEAR_RECORD.md) leaves an upstream region
unseen. Here the instrument covers the entire periodic box, but averages
one coordinate and samples at integer times. No information enters the box.

## Exact Euler solution

On the 2π-periodic three-torus with constant pressure use

    u = (V(y), 0, W(t,x,y)),     W = A(y) cos(x + (j−t)V(y)).

Let V rise smoothly from −π to π on [0,π], flat to all orders at both
ends, then reflect it on the other half. For instance rescale the
integral of the positive interior bump from the open-channel example.
Take A = V′ on the rising half and zero elsewhere. The flat ends make
this smooth. Divergence vanishes and the only nonconstant transport
equation is W_t + V W_x = 0. The map is a translation in x at each y
and is invertible. All fields have finite energy and stay smooth at
every finite time. This is a laminar solution.

Measure the y-average of W, retaining the entire x profile. Substituting
v = V(y) gives

    (1/2π) ∫_{−π}^π cos(x+(j−t)v) dv = cos(x) sinc(π(j−t)),

where sinc(z) = sin(z)/z with value one at zero. At integer time n
the reading is cos(x) if j=n and zero otherwise. Opposite signs of
the j=1 pulse have the same kinetic energy density everywhere and agree
at every integer sample through zero. At time one they give ±cos(x).
At half a unit before zero they are already distinguishable.

## Arbitrary future bits

Keep V fixed. The transport equation is linear in W, so sum the pulses
for j ≥ 1 with coefficients ±2^(−j). Every choice has zero readings at
all nonpositive integers and precisely the chosen signed amplitudes
times cos(x) at positive integers. Every fixed derivative on a compact
time interval costs only polynomial growth in j, so the series and all
derivatives converge uniformly there. The signs are recoverable at
x=0 with exact readings. A fixed noise floor limits how many can be
resolved. No probabilistic independence is assumed.

One can even match the energy averaged over x at every y and t.
Replace the jth cosine by cos(jx + j(j−t)V(y)). Integer cancellation
still holds since j(j−n) is a nonzero integer away from j=n. Orthogonal
x harmonics remove cross terms from the energy. This variant uses
unbounded spatial frequencies and is outside the next single-mode test.

## A sharp sampling boundary for the first harmonic

For W = Re[b(y) exp(i(x−tV(y)))] with arbitrary smooth complex b,
retain the whole averaged x profile, hence both quadratures. Suppose
all candidate velocities obey |V| ≤ M and the sample spacing is Δ.
If MΔ < π, the full exact past samples uniquely determine all future
samples in this class. This is a uniqueness statement without a
noise-stability guarantee.

Indeed the difference of two records at times −nΔ is the nth moment
of a finite complex measure on the arc z = exp(iΔV) for n ≥ 0.
If these moments vanish, the Cauchy transform ∫1/(w−z) dμ(z)
vanishes for |w| > 1 by series expansion. The complement of the
closed proper arc is connected, so it also vanishes near zero.
Expansion there gives all negative moments, exactly the future samples.
At equality the example above applies after scaling V by 1/Δ and
centering the pulses at jΔ with the original amplitude A. Thus any
strict increase in sample rate restores uniqueness for the stated
speed bound and first harmonic. This is related to [one-sided band-limited
prediction](https://arxiv.org/abs/1504.02298).

[ShearEcho.lean](ShearEcho.lean) checks scalar transport, exact integral
cancellation, the aligned value, the integer identity and finite
superposition. The periodic construction, infinite series and uniqueness
argument are on paper. The model assumes ordinary fluid time. It shows
what a sampling protocol can lose without turbulence or a loss of
smoothness. A turbulence-specific test should vary the sampling interval
and the spatial averaging separately.
