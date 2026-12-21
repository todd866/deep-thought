# How much noise can a circle of memories tolerate?

Store N distinct symbols in disjoint closed angular intervals. A feedback
map F acts first. An arbitrary angular error of magnitude at most r then
acts. Require **every point of each interval to remain in its own
interval**, including the endpoints. Measure angles in radians on a lift
to the real line. Take F increasing with F(x+2π) = F(x)+2π and assume
all distance ratios on the lift lie between 1/L and L, for L ≥ 1.

The exact largest common tolerance for these interval guards is

    r = π (L−1) / [N (L+1)].

At L = 3 the optimum is 45° for two symbols, 22.5° for four and 11.25°
for eight. Increasing the number of symbols by a factor of two buys
one extra bit and halves the error budget. This concerns one circular
coordinate with specified feedback and worst-case error assumptions.

## Where the space goes

Let w be one protected width and g the following empty gap. The endpoints
must move inward by at least r apiece. Their images are separated by at
least w/L. Across the gap the two images must separate by at least g+2r,
and can separate by at most Lg. Hence

    2Lr ≤ (L−1)w      and      2r ≤ (L−1)g.

Add and sum around the circle. Unequal widths and gaps cannot improve
the bound. For a sector of pitch P = 2π/N choose w = PL/(L+1).
Start at F(0) = r, use slope 1/L through the protected interval and
slope L through the gap. The endpoint F(P) = F(0)+P makes translated
copies join continuously. For any crossing of seams, adding the distance
inequalities on the pieces gives the same inequalities globally. At L = 1
the optimum is zero and the identity works with any disjoint intervals.

In [Lean](AngularMemory.lean), `packing` proves the arbitrary-spacing
bound from the endpoint inequalities and `equallySpaced` verifies the
optimal fundamental sector. The periodic extension argument above is
on paper. The construction is piecewise linear. No differentiability
assumption or energetic interpretation of L is needed.

## A smooth rule that also computes

For the [half-turn memory](HALF_TURN.md), begin at angle zero. Use the
following discrete update, where b is the next input bit.

    θ' = θ − a sin(2θ) + πb + e

For 0 ≤ a ≤ 1/2, the exact uniform error tolerance for correct running
parity at every step is a. Subtract the ideal half-turns. The residual
map is increasing in the weak sense, and sends the two endpoints of
[−π/4, π/4] inward by a before the error. Thus the sign of the cosine
always reads correctly. Above a, a constant positive bias chosen between
a and 1 forces a sign failure in finite time, even with only zero inputs.

The interpolation scales the three terms added to θ by the same fraction
of the step. The complex output has unit magnitude throughout, even
with angular errors. For a < 1/2 distinct points stay distinct for a
common input and error. This is a different feedback law from the
piecewise-linear optimum. The two tolerances answer different questions.

Run `sh atlas/check-angular-memory.sh` to verify the 14 Lean theorems.
