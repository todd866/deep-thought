# An exact obstruction that disappears with arbitrarily small slack

Take the even ring of 2n sites, n ≥ 2, with 0 ≤ a < 3b. We deform
one staggered straight motion continuously into its opposite, allowing
all sites to change simultaneously. The total squared circular endpoint
error is capped at 1/4 turns² throughout the deformation. This cap is
the least possible at any drag budget. The endpoint motions each have
drag B = n(5a/9 + b).

**Sharp result.** A path exists with drag at most B + E throughout if
and only if

    E ≥ max(0, (b − 3a)/4).

The threshold for switching at baseline drag is exactly a = b/3.
The size-independent positive penalty below that threshold applies to
every continuous deformation, regardless of update order or locality.

## Why every path pays

In the alternating sign convention let u and v denote the real winding
coordinates on even and odd sites. The odd vector starts at zero and
ends at all ones. At some point its maximum absolute coordinate is 1/2.
One such odd site exhausts the whole error budget. Every other site has
integer winding, and the remaining odd coordinates must be zero.

Put λ = b − a/3, A = a + 5b. At this point the excess over B is

    Σ S(uⱼ) + A v(v−1) − λv + 4bv(uᵢ + uᵢ₊₁)
    S(u) = A u(u−1) + λ(1−u)

where v is the exceptional odd winding. For any integer u, S(u) ≥ 0,
S(u) + 2bu ≥ λ and S(u) − 2bu ≥ −2b. The two neighbours are distinct.
For v = +1/2 these inequalities give excess at least (b−3a)/4.
For v = −1/2 the bound is (b−3a)/4 + 4a/3. This also closes the
possibility of bypassing the obstruction with negative windings.

The [midpoint shortcut](SLIP_GATE.md) attains the resulting bound.
The proof uses continuity of the maximum and does not require a first
crossing time, finitely many crossings or differentiability.

## The order of the quantifiers matters

For 0 < a < b/3, at baseline drag, Lean proves both statements together.

* At exactly 1/4 turns², switching is impossible for every finite ring
  of at least four sites.
* For every ε > 0, at 1/4 + ε turns², switching is possible for every
  sufficiently large even ring.

For a=1 and b=4 the exact penalty is 1/4 in drag units. At zero extra
drag, the [distributed construction](SLIP_LIFT.md) gives a sufficient
error allowance above 1/4 of 484/(41n+66) turns². For example, 2,358
sites suffice for 0.01 additional turns². This size bound is sufficient
only. The theorem makes no claim about an actual infinite ring.

The paths live in a space of proposed motions. The model does not
charge for deforming a plan, predict thermal lifetimes, or supply an
equation of motion for the reorganisation.

## Verification

Run atlas/check-slip-gate.sh and atlas/check-slip-threshold.sh.
The main results are sharp, threshold and vanishing_slack. The original
gate API remains available. Run python3 -B -m unittest
atlas/test_slip_threshold.py for a separate minimax search using integer
arithmetic and no winding cutoff on 35 cases plus a two-site exception.
That search checks midpoint paths. The Lean lower bound covers all paths.
