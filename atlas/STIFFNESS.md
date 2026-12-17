# Can an unlimited reservoir prevent concentration?

## Almost complete absorption can coexist with concentration

Use the [reversible two-channel map](PORT.md) with a separate hidden
coordinate for every mode, no second input (p = 0), and unit input
coefficient energy. The map is an involution on the joint space. Since
there is no clock, absorption here means the share on the hidden side
of a simultaneous relation. It implies neither transport nor persistence.

One fixed coupling suffices. For m = 2,4,8,... set R = m⁴ and take the
disjoint frequency blocks k = (a,R+b,c) with a,b,c from 1 through R.
Use cosine modes on the three-torus polarised along the unit projection
of e₁ onto k-perpendicular. Its first component is at least 1/√2.
Set g = 1/m throughout that block, h = √(1−g²). Other modes may have
g = 0. Each test state activates just one block with q = m⁻⁶ per mode.

    modes = m¹²             input energy = 1
    visible energy = m⁻²    hidden energy = 1 − m⁻²
    sum of visible coefficients = m⁵

All fields are smooth and divergence-free. In |x| ≤ 1/(4R) all cosines
exceed 1/2 since |k| ≤ √6 R. The first velocity component is at least
m⁵/(2√2) throughout that ball. Consequently ‖u‖₃ ≥ c m⁵/R = c m for
a fixed c > 0. Even the critical norm escapes while visible energy
vanishes. Coherent phases amplify the residual. This is a family of
configurations, not a trajectory or a finite-time singularity.

## A local condition that does protect the fluid

Consider an additional static selection rule, minimising

    J(u) = ∫ (|u−q|² + w(x)|∇u|²)

for a divergence-free source q with bounded L² norm. This harmonic
penalty assumes a physical cost of spatial variation. It does not follow
from reversibility. For constant w = ℓ² > 0, each Fourier coordinate
minimises (u−q)² + a u² with a = ℓ²|k|², giving gain 1/(1+a).
This fits the reversible map with p = 0 and gives a finite peak bound
at fixed ℓ by square summability in three dimensions. Excess cost per
mode is (1+a) times squared deviation from the minimiser.

A bounded excess still bounds J since J(0) = ‖q‖₂². It controls H¹
and hence L³, but need not control the peak. With q = 0 use a smooth
divergence-free compact bump scaled to radius r and amplitude r⁻¹ᐟ².
Its gradient cost stays bounded while its peak grows.

## One soft point

On ℝ³ take dimensionless w = min(1, |x|^β), β ≥ 0. For smooth compact
fields with bounded source and bounded cost, **β = 1 is the sharp
upper threshold for uniform L³ control**. This is an application of
[weighted interpolation](https://www.numdam.org/item/CM_1984__53_3_259_0.pdf),
not a new general Sobolev inequality.

For β ≤ 1 cut off near the origin. Away from it ordinary H¹ suffices.
For the inner piece v set r = |x|, H = ∫|v|²/r, D = ∫r|∇v|² and
G = ∫|∇(√r v)|². Integration by parts using div(x/r) = 2/r gives
G = D − 3H/4 (the small sphere boundary vanishes). The cutoff terms
are bounded by the L² norm. Interpolate v/√r in L² and √r v in L⁶.
Sobolev with constant C gives ‖v‖₃⁴ ≤ H C² G ≤ C² D²/3.

For β > 1 use v(x) = (M/ρ) φ(x/ρ) with a nonzero divergence-free
smooth unit-ball bump φ and q = 0. Its L³ norm is M‖φ‖₃ while cost
is at most M²(ρ‖φ‖₂² + ρ^(β−1)‖∇φ‖₂²). For each M choose ρ small
enough to make cost arbitrarily small. In particular a nonnegative C²
stiffness vanishing at an interior point is at most quadratic there
by Taylor expansion, so this failure applies. This tests a cost budget,
not exact minimisation at a variable stiffness.

[Stiffness.lean](Stiffness.lean) checks six algebraic steps covering the
mode minimum, excess, endpoint estimate given the analytic identities,
quadratic soft point scaling and coherent residual. The Fourier and
continuum arguments are on paper. No mechanism forcing the selection
rule or preserving its budget along a fluid history is assumed proven.
