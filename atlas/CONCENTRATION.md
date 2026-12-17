# What winding cannot control in a fluid

Can unchanged streamline topology and the exact unforced kinetic energy
balance bound the spatial L³ norm? Even starting from one fixed velocity
field, the answer for these constraints alone is no.

Choose a smooth compactly supported divergence-free field v on ℝ³ with
squared L² norm one. For example normalise (∂₂ψ,−∂₁ψ,0) for a suitable
smooth bump. Put D = ‖∇v‖₂² > 0 and fix viscosity ν > 0. For 0 < r ≤ 1 set

    t = (1 − r⁸)/(8νD),       u(t,x) = r⁻⁵ v(x/r⁴).

Every time slice is smooth and divergence-free. The dilation x ↦ r⁴x
carries the original oriented streamlines onto the new ones up to a
positive change of speed. This compares instantaneous streamlines,
not material trajectories. Vorticity also rescales by a positive factor.
The volume factor r¹² gives

    ‖u‖₂² = r²,       ‖∇u‖₂² = D r⁻⁶,       ‖u‖₃ = ‖v‖₃/r.

Since dt/dr = −r⁷/(νD), the exact balance
d(‖u‖₂²/2)/dt = −ν‖∇u‖₂² holds. Energy tends to zero and total viscous
dissipation is 1/2, yet the critical norm diverges at finite time.
The same v also admits a constant spatial scale path exp(−νDt)v
with the same balance and bounded L³ norm.

Neither path was derived from the momentum equation. This is a control
for proposed arguments, not a Navier–Stokes solution construction.
Any argument using only those shared constraints must admit both paths.
A useful next test for an oscillator model is whether it bounds the local
concentration of velocity across scales using the actual evolution law.
For the whole-space unforced problem a uniform spatial L³ bound up to a
potential first singular time would suffice under the hypotheses of
[Escauriaza, Seregin and Šverák](https://www.mathnet.ru/eng/rm609).
The [telescope](TELESCOPE.md) concerns sections on an open manifold and
supplies no such estimate.

## Reconstructing time from change

Start with an ordered differentiable path of smooth rapidly decaying
incompressible velocity fields. Let s label the path, with no duration
assigned. Set ω = curl u, E = ‖u‖₂²/2, Z = ‖ω‖₂²/2, A = 2νZ and
F = ∫ ω·((ω·∇)u) − ν‖∇ω‖₂². Assume A > 0. The unforced equations
give the energy and enstrophy balances by pairing momentum with u and
its curl with ω, integrating by parts (transport and pressure drop out).

For both balances to describe the same increasing differentiable clock,

    E′(s) = −A τ,     Z′(s) = F τ,     τ = dt/ds > 0.

Equivalently E′ < 0 and A Z′ + F E′ = 0. The duration is then forced:
integrate −dE/A. Relabelling the path by a smooth increasing parameter
with positive derivative preserves the test and the duration. A zero
of A, a flat clock interval or a discrete record needs separate treatment.
Passing two balances alone cannot establish the full momentum equation.

## A fixed shape cannot pass at two scales

Take the profile v above, Ω = curl v, P = ‖∇Ω‖₂² and S = ∫ Ω·((Ω·∇)v).
Use u(x) = ℓ^(−q) v(x/ℓ), 1 < q < 3/2. Define y = ℓ^(1−q), so
‖u‖₃ = y ‖v‖₃. With c = −ℓ dℓ/dt, substitution gives

    2E = ℓ^(3−2q),   2Z = D ℓ^(1−2q),   F = ℓ^(−1−2q)(y S − νP),
    (3−2q)c = 2νD,   (2q−1)cD + 2νP = 2y S.

Eliminating the clock gives y S = B where
B = ν[P + (2q−1)D²/(3−2q)] > 0. Since S is fixed, at most one scale
works. At amplitudes y and 2y at least one relative error |y S − B|/B
or |2y S − B|/B is at least 1/3. Equality occurs algebraically at y S =
2B/3. No claim that a velocity profile attains equality is needed.
For the original example y = 1/r. The energy clock assigns finite
duration even to infinitely many halvings of r. The second balance
rejects the path independently of how the stages are labelled.

[Stretch.lean](Stretch.lean) checks the scalar equivalence, elimination,
rigidity and sharp algebraic error bound. The calculus is on paper.
Changing profiles can change S, P and D. Hidden exchanges that alter
either balance require their own equations. Neither is excluded here.
