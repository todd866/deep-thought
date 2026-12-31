# How often must a fluid record be refreshed?

[Lean lemmas](PlaneReadout.lean) · [Numerical and exact checks](check_plane_readout.py) · [Reproduce](#reproduce)

A detector takes a movie of a plane through a three-dimensional fluid.
How many independently chosen numbers can the movie carry? An early
frame can show fine detail. Late frames have just as many pixels, but
viscosity can have erased almost all the useful contrast.

For the quadratic response at rest, a single preparation can fill a
constant fraction of the movie with independent real values in exact
arithmetic. **It costs exponential amplification to read them.** Allow
fresh input at selected frame boundaries and the answer changes.

Let K be the Fourier cutoff, F the number of frames and J the number
of load times, including the first. In the model below, for
1 ≤ F ≤ K/10 and large K, the minimum number of loads for transmitting
a fixed small fraction of K²F real values with polynomially bounded
input amplitudes and error amplification is

    J = Θ(max(1, F / log K)).

The constants can depend on the fraction and the allowed polynomial.
Here polynomial means some fixed power of K, uniformly in the family.
The lower bound also applies to matrix multiplication with that many
output entries. The matching construction is for **transport**.
It sends numbers supplied by an encoder. It does no matrix multiplication.

## Why this bears on the two nine-fourths

Under the [Kolmogorov scaling estimate](https://www.math.ucdavis.edu/~hunter/m280_09/ch2.pdf#page=14)
take K ~ R^(3/4) and F ~ K²/R ~ R^(1/2), for integral Reynolds number R.
The time between frames is one cutoff diffusion time. Over one outer
turnover the face has K²F ~ R² addresses, enough to label a square
matrix of side R. The bulk has K³ ~ R^(9/4) cells. This count suggests
a possible input size independently of a matrix algorithm.

The [instantaneous bulk construction](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/docs/RESOLVED_SIDE.md)
and the [delayed bulk construction](HIDDEN_PRODUCT.md) ask how large
a matrix product is recoverable with linear maps. Here we ask whether
the same scaling can survive a plane readout with limited precision.

* One preparation and polynomial gain force matrix side
  **n = O(K log K) = O(R^(3/4) log R)**. This holds even with arbitrary
  real linear maps. The bulk side R^(1+o(1)) cannot survive that restriction.
* To read a fixed fraction of R² entries, polynomial gain requires
  at least order **√R / log R** load times. With one load the required
  gain times the preparation scale is at least exp(Ω(√R)) up to a
  polynomial factor.
* For data transport, well-timed input achieves the load bound. A
  continuously driven turbulent flow might renew its own signals.
  Testing that would require a different analysis.

Neither numerical value of the matrix exponent nor a rank conjecture
enters this obstruction. K41 is used only to translate the result into R.

## The experiment

Use the incompressible, unforced Fourier–Galerkin equations on the
three-torus of side 2π between loads. Set K = 10L for an integer L ≥ 1,
use the maximum norm cutoff K, and take viscosity ν > 0. Start at
rest. At prescribed boundaries add first-order velocity increments,
linear in each input, to high modes with maximum norm at least 6L.
A fixed carrier is allowed. The load times carry no input data.
There is no direct forcing of the second-order field.

Read the mixed coefficient in the two input amplitudes at zero,
as in a second variation. At times t = s/(νK²), s = 1,…,F, multiply
z-vorticity by −ν, retain the three-dimensional Fourier cube of
radius 4L, then restrict to the plane z = 0. This order matters.
Each tangential Fourier coefficient is a sum over normal frequencies.
Use real sine and cosine coordinates. Each frame has at most
(8L+1)² real coordinates. Use the maximum absolute reading for noise.
Switching between a full sampling grid and Fourier coordinates costs
at most polynomial factors.

For the lower bound fix the second input. The first is a vector of P
real coordinates with maximum norm one. Let A bound the product of
the two first-order velocity Fourier ℓ² norms at every load, for every
such input. Between loads those norms can only decrease. Let D be
the gain of an exact linear decoder in maximum norm. More generally
the argument uses just the lower estimate

    ‖x‖∞ ≤ D ‖movie(x)‖∞.

For a square matrix product set Y = I and vary X, so P = n². Include
the cost of encoding I in A. The same obstruction applies to a decoder
of the full quadratic response by differencing the records for X and
−X to remove the pure terms. For a nonlinear Lipschitz decoder use
the distance between this pair of records. Input coefficients,
schedules and decoders may depend on K. We control the product AD
so that amplification cannot be hidden by rescaling the inputs.

## How many readings can remain strong?

Write r = p+q, b = |r|², d = |p|²+|q|²−b, using Euclidean squares.
On one interval of age s in frame units, the new mixed term at r has
the signed curl vertex times

    exp(−sb/K²) (1−exp(−sd/K²)) / d.

This follows by integrating the two heat evolutions against the
output heat propagator. The curl removes the pressure gradient.
Here d ≥ 24L², and the curl and advection together cost at most a
constant times K². Cauchy–Schwarz on the convolution at fixed r
bounds the resulting coefficient by C A exp(−sb/K²).
An old quadratic mode propagates freely at this order and acquires
the same exp(−sb/K²) factor during the interval. There are at most J
interval contributions and at most 8L+1 normal modes per plane
coefficient. Thus, for tangential frequency h at age s since the
most recent load, the mixed signal satisfies

    |movie(h,s)| ≤ C K J A exp(−s |h|²/K²).                     (1)

The constant C is absolute and can change between estimates.

First take J = 1. Keep only rows with s |h|²/K² < H, where H ≥ 1.
In frame s this keeps at most C K² H/s real readings by enclosing
the disk in a square. The radius is at least one since F ≤ L.
The total is at most C K² H (1+log F). If P exceeds this count,
the retained linear map has a nonzero kernel. Take a unit vector in
it. All remaining readings are bounded by (1), hence exp H ≤ C K A D.
Choosing H a sufficiently large multiple of log K rules this out at
polynomial AD. This proves the one-load side bound.

For the sharper fixed-fraction result take P ≥ c K²F for fixed c > 0.
Keep the rows with age s ≤ aF/J **or** |h|² ≤ aK². For sufficiently
small constant a > 0 depending only on c, and large K, these number
less than P. The early frames contribute at most aK²F and the
low-frequency disks at most C aK²F. A unit vector annihilating them
leaves only rows with s |h|²/K² > a²F/J. Therefore

    exp(a² F/J) ≤ C K J A D.                                 (2)

Taking logs proves the stated necessary rate. This argument permits
unrestricted mixing across all available positions and times.

## Filling the plane with independent data

For a block of B frames, 1 ≤ B ≤ F, put H₀ = 8L. Use a single
carrier cos(p·position) with p = (H₀,0,0), polarised along y.
For each L ≤ i,j < 2L and each of the B integers

    k = L + u floor(L/B),   0 ≤ u < B,

use a wave at q = (i−H₀,j,k) with cosine amplitude xᵢⱼₖ (0,−k,j)/K.
All waves are transverse and hidden in the high band. The paired
term at r = (i,j,k) survives. The other carrier sign sends the
difference outside the low cube. Conjugates supply the real cosine.
Products of two data waves miss the selected tangential block by
their first coordinate. For this pair d = 2H₀(H₀−i) is independent
of k. The reverse advection order vanishes because the data
polarisation has zero x component.

At each tangential pair (i,j) the selected plane cosine therefore gives

    yₛ = exp(−s(i²+j²)/K²) (1−exp(−sd/K²)) Σₖ cₖ zₖˢ xᵢⱼₖ,
    cₖ = ijk/(2Kd),       zₖ = exp(−k²/K²),       s = 1,…,B.   (3)

Here the factor 1/2 comes from the two cosines. Each cₖ and zₖ is
bounded above and away from zero uniformly. The prefactor in s has
reciprocal at most exp(O(B)) since d/K² ≥ 0.96. Dividing it out
leaves the first B moments, starting at power zero, of weights
cₖ zₖ xᵢⱼₖ on distinct nodes. This is invertible.

For completeness, order the nodes by u. Their separation is at least
c₀ |u−v|/B for an absolute c₀ > 0, by the mean value theorem and
floor(L/B) ≥ L/(2B). The inverse row at u consists of coefficients
of its Lagrange polynomial. Its absolute row sum is bounded by

    2^(B−1) (B/c₀)^(B−1) / [u! (B−1−u)!] ≤ exp(C B).

The numerator bounds the coefficient sum of the product of the
linear factors. For the last inequality use the binomial bound
2^(B−1) and (B−1)! ≥ ((B−1)/e)^(B−1), treating B = 1 separately.
Thus the decoder gain is at most exponential in B, independently
of L. Taking B = F gives L²F independent numbers with one load,
matching the exponential order of (2) for F much larger than log K.

## Clearing an old block without amplifying its error

Write F = q(B+1) + r with 0 ≤ r ≤ B. Run q cycles of B data frames
and one clearing frame, then r final data frames without a further
clear. This gives qB+r ≥ F/2 data frames and 2q + 1_{r>0} loads.
If B = F, one load suffices.

The previous first-order modes can
be replaced by adding the desired amplitudes minus their known linear
heat evolution. These increments depend linearly on the original data
and the prescribed carrier. They use no reconstructed data.

For each selected normal mode let z = exp(−b/K²), w = exp(−d/K²).
After B frames its quadratic output is cₖ v x where
v = zᴮ(1−wᴮ). For the clearing interval restore the carrier and set
the data amplitude to −v x/(1−w). The next value of this same mode is

    z cₖ v x + cₖ z (1−w) [−v x/(1−w)] = 0.

The cancellation takes place separately for each normal mode before
projection. The new data amplitude is at most twice the original
since w ≤ exp(−0.96) < 1/2 and |v| ≤ 1. The additive kick also
subtracts the surviving linear amplitude, so its size is at most
three times the original for this mode. At the next load subtract
the remaining linear field in the same way, including modes absent
from the new block.

Why is it enough to clear these modes? During every interval the
mixed source couples only the current first-order carrier and data.
Their sum and difference frequencies are exactly those checked for
(3). No old first-order term remains after the prescribed replacement.
At second order the old field enters only through the diagonal heat
propagator. Advection of an old quadratic mode by a new linear wave
would have degree three. Thus the selected block starts again with
zero mixed signal at every normal frequency. No quadratic state has
been overwritten. This is open-loop control and requires accurate
forcing.

Choose B = min(F, max(1, floor(log K))). At most two loads per cycle
suffice, at least half the frames carry data, and at least K²F/200
independent numbers get through. Fourier input norms are polynomial
by counting the driven waves. The maximum noise gain of the separate
block decoders is exp(O(B)), hence polynomial in K. This proves the
matching rate for any fixed fraction up to 1/200. The price here
counts load **times**. One load may set many Fourier amplitudes.

There is also a simple fully refreshed control. Use just k = L
and restore the carrier and the new first-order data at every
boundary. No clearing frames are needed. With y₀ = 0 the output is

    yₛ = z yₛ₋₁ + g xₛ,     g = cₖ z (1−w).

Two consecutive observations recover xₛ with noise gain at most 2/g.
This is uniformly bounded since g is bounded away from zero.

## A finite example

For K = 1,000, i = j = 100 the script computes the maximum absolute
row sum of the inverse of (3). The last column uses the simple
fully refreshed control with k = 100. Both columns measure sensitivity
to additive measurement errors in the chosen cosine coordinates.

| Frames | One preparation | Refreshed upper bound |
|---:|---:|---:|
| 4 | 3.02 × 10¹⁰ | 6,853 |
| 8 | 3.93 × 10²⁰ | 6,853 |
| 16 | 1.19 × 10⁴¹ | 6,853 |
| 32 | 2.31 × 10⁸² | 6,853 |
| 100 | 2.21 × 10²⁵⁶ | 6,853 |

The numbers are illustrative for these particular encoders. Equation
(2) is the bound that applies across designs.

## Scope and checks

The [inverse heat problem](https://galton.uchicago.edu/~guillaumebal/PAPERS/IntroductionInverseProblems.pdf#page=139)
already exhibits exponential sensitivity. Here the extra question is
how often an encoder must drive the hidden modes to keep a whole
plane movie useful. The idealised experiment grants exact real
forcing and access to the quadratic coefficient. Amplification of
higher orders, preparation errors, forcing work and the cost of
extracting that coefficient remain outside the model. The argument
does not describe a fully developed cascade, establish a singularity
or derive the matrix exponent from fluid mechanics.

### Reproduce

Use Python 3.10+ and a built Mathlib project.

    python3 -B atlas/check_plane_readout.py
    sh atlas/check-plane-readout.sh /path/to/mathlib4

The script compares the complete signed convolution and projection
with 100 exact rational coefficients for L = 1 through 4. It uses
high-precision decimals for seven matrix inversions, mode clearing
and the refreshed control. The decimals are numerical checks.

The 14 Lean lemmas cover the kernel and gain argument given the
discarded-row bound, heat inequalities, counting and rate algebra,
carrier identities, moment uniqueness, node spacing in the exponential
coordinate, clearing and the two-frame error bound. The fluid reduction,
lattice counts, norm estimates, interpolation bound and asymptotic
theorem are written proofs. Checked with Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. AI-assisted derivation,
independent AI critique and checks. No priority claim.
