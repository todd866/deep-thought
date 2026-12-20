# The surviving features are independent

In the [countable oscillator bank](ALIGNED_TAIL.md), the signal is
Y(t) = Σⱼ cⱼ ωⱼ sin(ωⱼt), with ωⱼ = 5⁻ʲ and |cⱼ| ≤ 1.
For each m ≥ 0 define the real moment

    Mₘ = Σⱼ cⱼ (25⁻ʲ)ᵐ⁺¹.

[Lean](EchoMoments.lean) proves that the Taylor coefficient of order
2m+1 equals (−1)ᵐ Mₘ/(2m+1)!. The proof differentiates the infinite
series on bounded complex disks and connects the derivatives to the
successive divided differences in the [timing result](ECHO_JETS.md).

With delays (n+2)⁻ᵖ for p > 0, two histories can fit one record with
finite total squared error exactly when they agree on all moments with
2p(2m+1) ≤ 1. If d moments survive, their attainable vectors contain
an open neighbourhood of zero in real d-dimensional space. In particular
these d features can vary independently. This concerns the dimension of
the moment image. It makes no claim about precision or finite bit counts.

## Construction

Vary just the first d amplitudes and leave the rest zero. With xⱼ = 25⁻ʲ,
the matrix mapping those amplitudes to moments has entries xⱼᵐ⁺¹.
The nodes are nonzero and distinct. Factoring out xⱼ from column j
leaves a transposed Vandermonde matrix, hence a linear isomorphism.
Continuity of the inverse puts a sufficiently small moment cube within
the image of the admissible amplitude cube. Lean checks this for every d.

## How small is the cube?

For this restricted construction, the largest centred cube has radius
1/maxᵢ Σⱼ |(A⁻¹)ᵢⱼ|. Each row bounds one amplitude, and matching the
signs of a maximal row attains the bound. The [fraction tests](test_echo_moments.py)
construct the inverse by Lagrange interpolation and verify the limiting
corner. The following values are rounded from rational arithmetic.

| Modes and moments | Radius |
|---:|---:|
| 1 | 1 |
| 2 | 0.0192 |
| 3 | 2.94912 × 10⁻⁵ |
| 4 | 1.88430 × 10⁻⁹ |
| 5 | 4.82349 × 10⁻¹⁵ |
| 8 | 3.31467 × 10⁻⁴⁰ |

These radii depend on the moment coordinates and on freezing all later
modes. They are neither a sensor noise threshold nor an upper bound on
the reachable set with all modes active. The numerical radii were
computed separately from the Lean existence proof.

Run `sh atlas/check-echo-moments.sh` and
`sh atlas/check-tests.sh -p test_echo_moments.py`.
