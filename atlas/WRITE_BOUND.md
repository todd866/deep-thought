# Writing the cubic memory at finite speed

Use [the same two circles and potential](CUBIC_MEMORY.md). To test
ordinary dynamics, add the dimensionless overdamped law

    r = P(z) − c,     ż = −conj(P′(z)) r,     ṙ = −|P′(z)|² r − ċ.

This is dissipative and uses a clock. It tests the topology under one
specific law. It does not derive metatime or reversible dynamics.

## Slow writing

Start in any exact well. Let v bound control speed. While |r| ≤ 1,
both |P(z) ± 2| ≥ 1 by the clearance of the control circles.
At least one of |z ± 1| is ≥ 1. If |z+1| ≥ 1 then
|z+2| ≤ 2|z+1|² and 1 ≤ |z−1|²|z+2| ≤ 2|z²−1|².
Negation handles the other case. Thus |P′|² ≥ 9/2.

The integrating factor for ṙ now gives |r| ≤ 2v/9 up to any first
exit. For v < 9/2 no exit occurs. The bounded residual and properness
of P also exclude escape to infinity. On pinning c at zero the residual
decays exponentially and the state converges to the lifted well.
Indeed the terminal image path contracts radially to zero inside the
unit disk. Appending it gives the endpoint condition for the previous
homotopy proof. This establishes both permutations from all three starts.

## Work and retention

For E = |r|², the imposed drive delivers power −2 Re(conj(r) ċ).
Differentiation gives E dot = power − 2|ż|². Total work W through
duration T equals final energy plus twice integrated squared speed.
For loop length L this gives W ≤ 4vL/9. When the middle state moves
to an outer well, |Re z(T)| > 1 since the subsequent pinned relaxation
cannot cross either wall at energy below 4. Cauchy–Schwarz thus gives
W ≥ 2/T. Both bounds scale as 1/T at constant speed. Neither accounts
for the equipment driving the control. The static barrier remains 4.

## Fast failure

Starting at zero, while |z| ≤ 1/2 the speed is at most
(15/4)(45/8) = 675/32 by |c| ≤ 4. If T < 16/675 there is no time
to exit that disk. At the end |P| ≤ 13/8 < 2, so the pinned state
cannot cross either wall and returns to the centre. The only stationary
point there below energy 4 is zero. Compact sublevels and strict
energy decrease away from stationary points imply convergence.
These sufficient regimes leave the transition speed open.

[Lean](WriteBound.lean) checks the scalar and complex inequalities.
The ODE arguments are on paper. [Numerical tests](test_write_bound.py)
integrate [the overdamped equation](write_bound.py) and check work,
refinement and branch outcomes. A terminal label uses the real-part
walls and is meaningful for retention only with terminal energy below 4.
