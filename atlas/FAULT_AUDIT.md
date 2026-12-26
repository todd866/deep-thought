# What it costs to certify memory without a convenient identifying clue

In the [shared fault model](SHARED_FAULT.md), fix d ≥ 2 and a target
memory panel size n ≥ 4·20000² d⁴. All individual error rates are 49%.
An observer must distinguish these promises with error ≤ 1/3 on each.

* A has probability at least 4/5 of zero bias, so its channel contrast
  never exceeds 1/5 and it fails the balanced history task at any size.
* B has channel contrast at least 1/2 on n cells, enough for the task.

Count actual error signs read. A fresh panel draws a fresh regime.
An observer can request another independent sign from any existing
regime or start a new one after each reading. Only the signs are observed.

**The worst-case reading budget is between n/72000 and 192n.**
The lower bound holds even with both candidate laws known in advance,
identical observations through order d and a difference at order d+1.
It survives adaptive stopping and revisiting panels. The upper test
requires only the promises. Constants are deliberately loose.

At the smallest n considered, the cost is Θ(d⁴). The [quadratic
recognition result](FAULT_WIDTH.md) describes the easiest pairs.
Knowing the candidates alone does not guarantee an inexpensive clue.

## A test for the whole promise class

Read 192 independent panels of width n. Score each by the sign of its
sum, assigning zero to a tie. Its mean is the channel contrast by the
[majority identity](FAULT_EDGE.md). Classify as B if the average is
at least 7/20. The distance to either promised mean is at least 3/20.
Variance at most 1/192 bounds error by 400/(192·9) < 1/3.

## A pair with very little information per reading

Take unscaled interpolation nodes

    0, a = 1/10000, b = 1/100, c = 1/10, j² for 1 ≤ j ≤ d−2.

As in the [interpolation proof](FAULT_EDGE.md), normalise reciprocal
products of differences so the zero node has weight one. Split by sign
and divide each side by the common positive total. Call the resulting
laws A₀ (contains zero) and B₀. Moments agree through d and differ at
d+1. The extra small nodes control the second moment of both laws.

The absolute weight at b before normalisation is

    a/(b−a) · c/(c−b) · ∏ⱼ (1−b/j²)⁻¹ < 1/40.

Indeed the product's denominator is at least 1−Σ b/j² ≥ 0.98.
At j² the absolute weight is

    [2(D!)²/((D−j)!(D+j)!)] · ∏_{x in {a,b,c}} x/(j²−x)
    ≤ 16abc/j⁶,     D = d−2,

by factoring differences of squares. Since Σ 1/j² ≤ 2, the square
nodes together contribute at most 32abc to both mass and second
moment. A₀ contains neither a nor c. Its mass away from zero is below
1/10 and E X² ≤ b²/40 + 32abc ≤ 1/100000. Moment matching transfers
this to B₀. These arguments include d = 2 with an empty square list.

Scale X to Z = 20000 X/√n. Then Z ≤ 1/2, E Z² ≤ 4000/n and B₀
has Z ≥ 2/√n. Give each scaled law mass 9/10 and add the same atom
of mass 1/10 at 1/5−9 E Z. This gives mean 1/50. The anchor exceeds
0.17 by the second moment bound and is also above 2/√n. A retains at
least (9/10)/(1+1/10) > 4/5 at zero. On B the conditional sample-mean
variance bound gives majority error ≤ 1/(nZ²) ≤ 1/4, as required.

## Why adaptive searching cannot evade the cost

Use an auxiliary experiment R with the same anchor branch. On the
other branch return fair signs. For comparison with either candidate P,
draw that candidate's latent bias for each non-anchor panel under both
experiments. Under R it has no influence on any reading. The observed
law R is the same in both comparisons.

Compute relative entropy in the direction R to P, in natural units.
Include the latent draws and any private random seed for this calculation
only. The policy still acts solely on its seed and observed transcript.
The draws and policy decisions contribute zero by the chain rule.
An anchor reading contributes zero. Each other reading contributes

    KL(fair || bias z) = −log(1−z²)/2 ≤ z².

Under R the number of visits to a non-anchor panel is independent of
its unused latent bias, even when the observer returns after inspecting
other panels. Thus averaging charges at most 4000/n per reading.
Dropping the latent variables cannot increase relative entropy. With
a hard budget T, each observed KL is at most 4000T/n.

By Pinsker's inequality each candidate lies within √(2000T/n) in total
variation of R. The decision event requires separation at least 1/3,
so 1/3 ≤ 2√(2000T/n), proving T ≥ n/72000.

Even an almost surely terminating policy with expected cost M on B
must have M ≥ n/1728000. Truncate after floor(6M) readings, answering
A on timeout. This loses at most 1/6 of B success by Markov and cannot
hurt A. Applying the same argument with separation 1/6 gives the claim.

## Scope

[Lean](FaultAudit.lean) checks the logarithmic cost, its independent
weighted charge, a budget rearrangement in units u = n/20000²,
and two mass and moment estimates. [Audit](check-fault-audit.sh).
Interpolation, sequential relative entropy and the statistical test
are paper arguments. [Code](fault_audit.py) constructs rational laws
at the smallest n and scores panel counts. [Tests](test_fault_audit.py)
check selected orders through 100 and an early stopping example.
The observer is given direct fault access. This result concerns a
promised gap at a specified size, not detection of arbitrary eventual
success from finite observations.

[Without a size promise](FAULT_STOP.md), provisional answers can stabilise even though a uniformly reliable final verdict may never arrive.
