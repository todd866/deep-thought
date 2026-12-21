# How many sites must move off target together?

In the [continuous switching problem](SLIP_THRESHOLD.md), fix 2n ≥ 4
sites and 0 < 3a < b. Keep drag at or below the common endpoint drag
B = n(5a/9 + b). Let ε denote the permitted excess above 1/4 turns²
of peak summed squared circular error.

**Every continuous switch has a moment when one odd site is half a
turn off target and at least c²/ε other sites are off target together,**
where c = (b−3a)/(48b). Here ε > 0. At that moment, writing d for the
absolute deviations of all remaining sites, Lean proves

    Σ dⱼ ≥ c,       Σ dⱼ² ≤ ε,       (# nonzero dⱼ) ε ≥ c².

Consequently each individual remaining deviation is at most √ε.
Even the effective number (Σ dⱼ)²/Σ dⱼ² is at least c²/ε. Counting
arbitrarily tiny deviations as active is therefore unnecessary for
the conclusion of growing participation. The constant is conservative.

## Size law

Any feasible ε is at least c²/(2n). Conversely the earlier contracted
path works with ε = 4(b−a/3)²/[a(5a/9+b)n]. Thus the infimum extra error
has order 1/n. The coefficient is still open. On any sequence of paths
with ε ≤ C/n, at least c²/(2C) of all sites must participate together
in addition to the crossing site. Increasing ring size alone cannot
achieve this scaling if only a fixed number can deviate at once.

## Proof

Continuity forces the largest absolute odd winding through 1/2. Keep
one such coordinate, set the other odd windings to zero, and round the
even windings to integers clipped to {0,1}. This reference configuration
costs at least B+(b−3a)/4 by the earlier obstruction.

The drag decomposes into overlapping rows with half the even site terms
on each side of an odd site. Each row is convex. Its tangent at the
reference point bounds the possible saving by 6b times each neighbouring
even deviation plus 12b times the remaining odd deviation. Rounding to
an integer outside {0,1} cannot improve the tangent estimate because
the derivative points outwards there. Summing charges each even site
twice. This gives the absolute-deviation floor. Cauchy–Schwarz on the
nonzero deviations then gives the participation bound.

## Exact arithmetic check

For a=1, b=4, on the contracted path at the first odd half-turn, exclude
that site. These are snapshots, not maxima over the path.

| Sites | Largest remaining deviation | Sum of deviations | Sum of squares |
|---:|---:|---:|---:|
| 16 | 0.111675 | 1.172589 | 0.102889 |
| 64 | 0.031930 | 1.484761 | 0.038998 |
| 256 | 0.008280 | 1.577343 | 0.010849 |
| 1,024 | 0.002090 | 1.601577 | 0.002787 |

At that crossing there are n−2 long and n+1 short helpers with respective
errors 44/(41n+66) and 22/(41n+66) turns. Their absolute sum approaches
66/41 while their squared sum approaches zero. This limit concerns one
construction. The lower bounds above apply to every admissible path.

Run atlas/check-slip-helpers.sh and python3 -B -m unittest atlas/test_slip_helpers.py.
The result describes simultaneous deviations in a family of proposed
motions. It gives no dynamics, causal communication law or thermal cost
for coordinating the sites.
