# Local pairing protects a collective signal

The [balanced code](MOMENT_CONTRAST.md) cancels a common offset.
Now put the sites on a line. Allow the disturbance to change by at most
d > 0 between neighbours, with no bound on the common offset. Read the
signed mean with one sign pᵢ ∈ {−1,+1} per site. A signal encoded as
pᵢx contributes exactly x regardless of layout.

[Lean](MomentLayout.lean) classifies the layouts minimising worst-case
absolute disturbance in the signed mean. For N = 2m > 0 the minimum is
d/2. It is attained exactly when each consecutive disjoint pair has
opposite signs. Each pair may independently choose its orientation.

| Six sites | Worst absolute disturbance |
| --- | ---: |
| + + + − − − | 3d/2 |
| + − + − + − | d/2 |
| + − − + + − | d/2 |

Thus eight layouts achieve the optimum at six sites. For m pairs there
are 2ᵐ such choices. A local rule leaves exponential freedom while
preserving the same worst-case guarantee.

## Why the spatial order matters

Let Pⱼ be the sum of the first j signs. An unbalanced layout admits
unbounded error from a constant disturbance. For a balanced layout the
sharp bound is

    (d/N) ∑_{j=1}ᴺ |Pⱼ|.

Summation by parts puts each neighbouring difference against the
corresponding prefix sum. Choosing the sign of every difference to match
that prefix attains the bound. The formal sequence includes one extra
edge after the last site. Any finite profile extends constantly over
that edge, whose coefficient is zero for balanced signs.

Two successive prefix sums differ by one in absolute distance, so
their absolute values sum to at least one. Equality in every disjoint
pair forces each even prefix sum back to zero, giving the pairing rule.

This measures one signed readout with bounded spatial differences.
It does not assert a threefold change in population threshold, stochastic
variance, or biological performance. It assumes the sign layout is given.

Run `sh atlas/check-moment-layout.sh` from the repository root.
