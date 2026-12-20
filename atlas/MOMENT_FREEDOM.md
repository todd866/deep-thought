# Two unique records and an infinite family everywhere else

Take the first d exact [collective moments](ECHO_MOMENTS.md) of the
fixed oscillator bank. Restrict the target vector to the [largest centred
cube](MOMENT_WIDTH.md) of independent variation, with radius R(d).

[Lean](MomentFreedom.lean) proves a dichotomy for every d ≥ 1.

* The alternating corner (+R, −R, +R, …) and its negative each have a
  unique bounded history.
* At every other point, including all other corners, there is a finite
  index L such that **every** assignment of amplitudes in [−1,1] to all
  modes j ≥ L extends to a history with exactly the prescribed moments.

The faster modes may have to change with the chosen tail. Two such
histories can differ by 2 in every tail coordinate. The cube is a subset
of the attainable region. No classification outside it is claimed.

## Where freedom starts

Put n = d−1, xⱼ = 25⁻ʲ and P(X) = ∏ᵢ (xᵢ−X) over 0 ≤ i < n. Write A for
the dot product of the coefficients of P in ascending order with the
target moments. Let Wⱼ = xⱼ P(xⱼ), M = Σⱼ Wⱼ and H(L) = Σ_{j<L} Wⱼ.

All tail assignments from L onward are possible exactly when

    |A| + 2 [M − H(L)] ≤ M.

The worst assignment spends the tail weight entirely against the target.
The remaining head must cover that deficit. Conversely, choosing one
common amplitude for the head can match A whenever the inequality holds.
The earlier triangular construction adjusts indices below n to solve the
other equations without changing the requested tail.

The partial sum telescopes to ∏_{i=0}^n (xᵢ−x_L)/(1−x_{n+1}).
It approaches M but never reaches it at any finite L. The only targets
in the cube attaining |A| = M are the two alternating corners, because
all polynomial coefficients are nonzero and alternate in sign.

## Four features

Scale the positive alternating corner towards zero. For a fraction r
of that corner, A = rM. The first free index is zero-based.

| Fraction r | First index L with unrestricted tail |
|---:|---:|
| 0 | 4 |
| 0.9 | 4 |
| 0.99 | 5 |
| 0.999999 | 8 |
| 1 | None, unique history |

Exact equality matters here. The unique corner is compatible with
arbitrarily close records that leave infinitely many amplitudes free.
This is a statement about exact limiting features and the amplitude
bound. It does not establish spontaneous alignment in the dynamics.

Run `sh atlas/check-moment-cube.sh`, `sh atlas/check-moment-freedom.sh`
and `sh atlas/check-tests.sh -p test_moment_freedom.py`.
