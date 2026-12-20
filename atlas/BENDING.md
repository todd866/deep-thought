# When a hidden curvature reversal costs too much

The [hidden polynomial](HIDDEN_JET.md) counterexample allowed unlimited
bending. Keep only the endpoint constraints P(0)=P′(0)=P(L)=0 and P′(L)=A
for L>0. Charge B = ∫₀ᴸ P″(x)² dx. This is a mathematical regularity
assumption, with no conversion to heat or physical energy.

For any twice continuously differentiable path the cubic C(x)=Ax²(x−L)/L²
gives the exact decomposition

    B = 4A²/L + ∫₀ᴸ (P″−C″)² dx.

The cross term vanishes because the paths and slopes agree at both ends
and the fourth derivative of C vanishes. Lean proves this with an explicit
antiderivative and the fundamental theorem of calculus.

At the target root the Gauss expression is
K = (1/(1+L²)−A²)/(1+L²). Thus B ≤ 4/[L(1+L²)] rules out negative
curvature there. At equality a cubic with A²=1/(1+L²) reaches zero.
Increasing the magnitude of its slope slightly gives negative curvature.
This threshold is sharp for these endpoint constraints. Adding further
observations can raise the cost. The bound does not cover non-root targets.

[Lean](Bending.lean) checks the path bound, attaining cubic, link to the
previous Gauss expression and exclusion. The geometric identification is
still a paper step. Run `sh atlas/check-bending.sh` and
`sh atlas/check-tests.sh -p 'test_bending.py'`.
