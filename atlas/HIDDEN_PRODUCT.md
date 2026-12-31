# A matrix product from motion below the resolution limit

[Lean lemmas](HiddenProduct.lean) · [Exact Fourier check](check_hidden_product.py) · [Reproduce](#reproduce)

Put two signals into a fluid. Neither signal, nor its linear evolution,
is visible to a coarse detector. After a positive interval the detector
can read their products in the motion that **is** visible.

How large a square matrix product can this carry? For the calibrated
observation defined below the maximum side is

    m(K) = K^(3/ω + o(1)).

K is the Fourier cutoff. The exponent ω measures the real bilinear rank
of matrix multiplication. With the Kolmogorov calibration K = Re^(3/4+o(1))
and the [external value ω = 9/4](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean),
this gives **m = Re^(1+o(1))**. Within this model an exponent of one
for the recovered side is equivalent to ω = 9/4 given the cutoff.

The earlier [Nine-Fourths comparison](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/docs/RESOLVED_SIDE.md)
concerns an instantaneous interaction with unrestricted linear maps.
This construction reads only the low frequencies of a positive-time
response. The upper bound uses a restriction on calibration. We give
two versions, one for a single delay and one for a range of delays.

## What is being measured?

Use the unforced, unit-density, incompressible Fourier–Galerkin
Navier–Stokes system on the three-torus of side 2π, viscosity ν > 0.
Keep the integer wavevectors with maximum coordinate magnitude at most
K = 10L for a positive integer L. Take the usual orthogonal projection
onto divergence-free modes after quadratic advection. Use real fields.

* Two linear maps encode matrices X and Y into fields U and V whose
  waves have maximum coordinate magnitude at least 6L.
* Start at h(U+V). At time t = s/(νK²), retain only waves of maximum
  coordinate magnitude at most 4L of the z component of vorticity.
* Take the **coefficient of h² at h = 0** in that observation, multiplied
  by −ν/[K²(1−Z)], where Z = exp(−s/K²). This is a known scalar calibration.
  Both lower orders vanish. A final linear map must return XY exactly
  for every pair of matrices.

The finite system has a smooth small-amplitude expansion at rest.
The coefficient can be approached by sending h to zero. An exact
coefficient at one delay does not mean one noisy measurement at a
nonzero amplitude gives an exact answer.

### Which calibrations count?

1. **One delay.** Set s = 1. In fixed real Fourier coordinates each
   entry of the two input maps and the output map is a rational
   function of Z with real algebraic coefficients, regular at Z = 1
   and defined at the observation. The displayed common normalisation
   is already included in the observable. This permits exact division
   by the gain of each selected mode.
2. **A window.** Allow arbitrary real coefficients. Use the same
   analytic family of the three maps for every s in [1,2], extending
   real analytically through the intervening interval to s = 0. Require
   exactness over that window. The apparatus can know s. No observations
   at zero delay are supplied.

Both versions have the stated exponent. The first puts a condition
on the numbers used in the apparatus. The second puts a condition on
how one apparatus works across delays. The claim with arbitrary real
maps at one isolated delay remains open here.

## The upper bound comes from two ends of the heat law

At quadratic order the equation propagates each input wave by heat,
applies the quadratic advection once, then propagates the output by
heat. For p+q=r put A = |p|²+|q|² and b = |r|², with Euclidean squares.
The bands give A ≥ 72L² and b ≤ 48L². In particular d = A−b > 0.
The time integral is

    ∫₀ᵗ exp(−ν[Aτ+b(t−τ)]) dτ = (Zᵇ − Zᴬ)/(νd).

After normalisation, each signed quadratic interaction has its
instantaneous curl coefficient, with a common sign and factor 1/K²,
times the polynomial

    H(b,d;Z) = (Zᵇ + … + Z^(b+d−1))/d.

**At Z = 1 every polynomial is one.** For the single delay, Z =
exp(−1/K²) is transcendental by [Hermite–Lindemann](https://isa-afp.org/entries/Hermite_Lindemann.html).
Clear the calibration denominators in each coefficient identity in X
and Y. A polynomial with algebraic coefficients vanishing at this
number vanishes identically. Hence every identity specialises to
Z = 1, where the cleared denominators are nonzero. For a window the
real analytic identity theorem instead extends equality to s = 0.

This reduces either device to an instantaneous matrix restriction.
Take the mixed part by subtracting the pure X and pure Y responses.
On a (4K+1)³ grid, products of two input polynomials have no aliasing.
The two advection orders require at most 18 real scalar products per
grid point. Differentiation, projection, curl, sampling and the three
specialised maps are linear. Thus

    rank(XY at side n) ≤ 18(4K+1)³.

This rank counts separated scalar products. Taking logarithms gives the
upper exponent 3/ω. Evaluating an identity at Z = 1 is a proof step,
not a fast physical method for predicting a flow.

**At Z = 0 every surviving polynomial is zero.** The output with b = 0
vanishes by curl. In the single-delay model, if all three maps are
also regular at zero, the same polynomial argument makes every output
zero there. It then cannot equal even one nonzero target product.
In particular fixed algebraic weights alone fail even with the stated
common normalisation. Here Z = 0 represents the limit of large delay.

There is a quantitative version. Suppose the inputs are regular at
Z = 0 and the decoder has maximum pole order P there. Every mode with
b > P contributes a matrix of coefficients tending to zero as Z tends
to zero. Fix X to the identity and vary Y. Through all remaining real
vorticity coordinates the map has rank at most (2⌊√P⌋+1)³ for each
sufficiently small positive Z. Conjugate pairs count as two real
coordinates. The rank bound survives the limit because the larger
minors vanish. The limit is the identity on n² coordinates. Hence

    n² ≤ (2⌊√P⌋+1)³.

The pole measures extrapolated calibration at long delays. It need not
imply a large gain on the operating window.

## Placing the products in the fluid

Take a set S inside {L,…,2L−1}³ with no nonconstant midpoint triple.
Write H₀ = 8L. At each a = (x,y,z) in S choose

    pₐ = a + (H₀,0,0),          qₐ = a − (H₀,0,0),
    Aₐ = (−y,H₀+x,0)/H₀,        Bₐ = (−z,0,x−H₀)/H₀.

Encode scalar lists f and g as sums of fₐ Aₐ cos(pₐ·position) and
gₐ Bₐ cos(qₐ·position). Dotting each wave with its polarisation gives
zero. Both lists are hidden. Target the cosine at rₐ = 2a.

A signed pair reaching 2a must use one p and one q, both with the
positive sign. Indeed the first coordinate of either base point is
in [L,2L), so a carrier difference of magnitude 16L is impossible.
The difference of two base coordinates is too small and a negative
sum has the wrong sign. Thus the two base labels have midpoint a
and must both equal a. This excludes self-interactions as well as
cross-talk from other products.

For a matched pair A·q = 2y and B·p = −2z. The first component of
(A·q)B + (B·p)A vanishes and its second is −2z(1+x/H₀).
Curl removes the pressure term. Including the cosine product factor
of one half, the observed coefficient is

    Gₐ fₐ gₐ,    Gₐ = [2xz(1+x/H₀)/K²] H(b,d;Z).

On 1 ≤ s ≤ 2 all powers in the average lie between exp(−12) and 1,
since A ≤ 6K². Therefore exp(−12)/50 ≤ Gₐ ≤ 1/10. Division is allowed
in both calibration classes. Only the individual fluid gains have
been bounded here.

### How many fit?

For large L use D = ⌊√log L⌋ digits in base 2B with
B = ⌊L^(1/D)/2⌋, retaining digits 0 through B−1. Group vectors by
squared Euclidean length. One group contains at least
B^D/[1+D(B−1)²] vectors. Midpoints create no carries and a sphere
has no nonconstant midpoint triple. Translate the resulting integers
by L and take their Cartesian cube. This [Behrend construction](https://arxiv.org/abs/0801.4310)
gives |S| = K^(3−o(1)).

For any side whose bilinear rank fits, take its separated linear forms
as f and g, divide each output by Gₐ, and apply the linear reconstruction.
For a fixed size, existence of a real algorithm with a given number of
products is a finite system of polynomial equations over the rationals.
[Tarski transfer](https://www.math.uni-konstanz.de/algebra/WS0910/Notes09.pdf)
therefore gives a choice of real algebraic coefficients. Using
rank(n) = n^(ω+o(1)) proves the matching lower exponent in both classes.

## What this establishes

The same three-dimensional fluid response permits the construction
and limits its capacity. Fine-scale motion can make a prescribed
calculation visible at coarse resolution. The [hidden stress example](HIDDEN_STRESS.md)
shows why an initial record can miss the sign of a subsequent change.

The two exponents remain inputs with separate justifications. The fast
matrix algorithm is in the linear maps. We have not shown that a freely
evolving turbulent fluid chooses those maps, or charged for making,
routing or measuring them. The estimates give no constant fraction of
Re as a lower bound on side, no finite-amplitude accuracy guarantee
and no resolution of general Navier–Stokes regularity.

## Reproduce

Run with Python 3.10+ and a built Mathlib checkout.

    python3 -B atlas/check_hidden_product.py
    sh atlas/check-hidden-product.sh /path/to/mathlib4

The Python script evaluates the signed Fourier convolution including
the projection, both orders and all self terms. It checks 16 basis
pairs of a seven-product 2×2 algorithm, a scaled time of one using
decimal arithmetic, and 64 slots using exact coefficients. Inserting
an arithmetic progression creates an unwanted product.

The twelve Lean lemmas cover the polynomial identity, specialisation
given transcendence, the zero obstruction, band gap, signed isolation,
polarisation, scalar gain bounds, slot decoding and exponent arithmetic.
The PDE expansion, analytic continuation, larger pole bound, packing
asymptotics, tensor reduction and external exponent are written
arguments or cited inputs. The derivation builds on the programme's
finite-time packing and instantaneous rank work. AI-assisted mathematics
and checks, with no priority claim. Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
