# Which coupling geometry can support a diffuse response?

The winding paths still use the original ring drag. For the separate
static readout model, allow **any** finite symmetric nonnegative matrix
P, with zero diagonal and every row summing to one. At every site other
than the source o require

    (1+μ) hᵢ = Σⱼ Pᵢⱼ hⱼ

with μ > 0 and nonnegative h. This normalises the [uniform pinned
ring](SLIP_STATIC.md) by dividing its equation and pinning by two.
Let the source read 1/2. Define

    Q = Σⱼ Pₒⱼ²,    H = Σᵢ≠ₒ hᵢ,    S = Σᵢ≠ₒ hᵢ².

The reciprocal 1/Q is the effective number of neighbours at the source.
It equals the actual degree for equal positive weights. Many negligible
links need not increase it appreciably.

## A two-sided bound

Lean proves

    Q / [4(1+μ)²] ≤ S ≤ Q / (4μ²).

The lower bound follows from the direct source term. For the upper
bound multiply each equation by hᵢ and sum over nonsource sites.
Symmetry and 2xy ≤ x²+y² bound the internal contribution by S.
Cauchy–Schwarz on the remaining source term gives the result.
At fixed positive μ the squared response goes to zero exactly when Q
does, for any sequence of such equilibria.

## Retuning the pinning

For a required total H ≥ c > 0, summing the equations gives
μH + Σⱼ Pₒⱼ hⱼ = 1/2. Thus S ≥ Q[c/(1+2c)]² even if μ varies.

In the switching model with 0 ≤ 3a < b, take c = (b−3a)/(48b).
At baseline drag and peak squared error 1/4 + ε, every continuous
switch has a snapshot where any direct equilibrium representation
must have effective source degree at least [c/(1+2c)]²/ε.
For equal ring weights Q = 1/2, recovering the previous bound.
The source and the weights may be chosen after seeing the snapshot.

## A matching example for the response statistics

On N sites with all off-diagonal weights 1/(N−1), choosing
μ = 1/(2c) − 1/(N−1) gives hᵢ = c/(N−1) off source for 0 < 2c < N−1.
It attains S = c²/(N−1), the least possible for H ≥ c by Cauchy–Schwarz.
Conversely this flat profile forces equal source weights. It leaves the
couplings among the other sites underdetermined.

This construction meets the two aggregate requirements. It does not
show that a complete switching path, its signed phases or a physical
dynamical law can be realised by this equilibrium model.

## Independent calculation

For 16 sites at μ=1 mix a fraction r of ring coupling with 1−r of
uniform complete coupling. The first three rows all have 15 neighbours
per site. Values are rounded from rational linear solves.

| r | Effective neighbours | H | S | H²/S |
|---:|---:|---:|---:|---:|
| 0 | 15.00 | 0.46875 | 0.014648 | 15.00 |
| 1/4 | 10.67 | 0.46293 | 0.015717 | 13.63 |
| 3/4 | 3.22 | 0.41351 | 0.026173 | 6.53 |
| 1 | 2.00 | 0.36603 | 0.038675 | 3.46 |

Run atlas/check-slip-spread.sh and python3 -B -m unittest atlas/test_slip_spread.py.
The tests cover 36 weighted systems and three tuned flat profiles.
