# Protection limits how a register can be rewritten

Use the renewed Poisson kicks in [Graph dephasing](GRAPH_DEPHASE.md),
with a connected positive-weight graph on at least two sites. Let g > 0
be its minimum cut weight. The protected two-dimensional subspace is
spanned by the all-zero and all-one words, denoted 0 and 1 below. This
note starts with the pure word 0. It does not assume the earlier thermal
preparation is a pure codeword.

## Uniform bound over time-dependent control

Use a prescribed Hermitian Hamiltonian H(t) on these same sites, with
ℏ = 1. Suppose H₀₁ = 0 throughout. Every sum of terms each leaving at
least one site untouched has this property, even with simultaneous
terms covering all sites. Each spectator gives a factor ⟨0|1⟩ = 0.

Let f and s be the final populations of 1 and 0. Let P = Tr(ρ²) be purity.
Define the integrated squared coupling from the two endpoints by

    E = ∫₀ᵀ Σ_{b ∈ {0,1}, y outside the pair} |H_by(t)|² dt.

For 0 < E < ∞ the following inequalities hold.

    g (1 + f − s)² ≤ E (1 − P(T))
    f ≤ sqrt(E / (E + 4g)) < 1.

Here f is a population. E has units of inverse time and is not heat or
thermodynamic work. For example f ≥ 0.99 requires E/g ≥ 197.005…
irrespective of pulse shape. This is a necessary condition only.
At E = 0 the endpoint currents vanish almost everywhere. The bound
permits approaching unit transfer as the control budget diverges.

## Why population transfer costs purity

The assumed equation in the word basis is

    ρ̇_xy = −i[H,ρ]_xy − R(x,y)ρ_xy.

This uses independent fresh increments. The same equation cannot be
assumed for the frozen-frequency model under a drive. We exclude extra
ancillas, feedback from an observed environment, postselection, further
dissipators and impulsive idealisations. Take continuously differentiable
trajectories with integrable terms as in the Lean statement.

For B = ρ₁₁ − ρ₀₀, expand the commutator. Then B' is a sum of
2 Im(h_i z_i), with one channel per endpoint b and intermediate word y.
Here z_i = ρ_yb and h_i = H_by for b = 1 or −H_by for b = 0.
Diagonal terms have zero imaginary part. The direct term is absent.
A trajectory confined to the protected subspace therefore has B' = 0.
A diagonal local field can still advance the relative phase perfectly.

Cyclicity of trace cancels the Hamiltonian contribution to P'. Thus

    −P' = 2 Σ_{x,y} R(x,y)|ρ_xy|² ≥ 4 Σ_i R_i |z_i|².

Both orientations of each channel occur. The two endpoint channel lists
are disjoint. All rates R_i are at least g by the cut bound. For any real a,
completing a square and summing yields

    2ag B' ≤ a² Σ_i |h_i|² + g(−P').

Integrate and set a = g(B(T)−B(0))/E. This gives the first bound.
For the second use P(T) ≥ f² and 1+f−s ≥ 2f.

## A control that bypasses the bound

H = |0⟩⟨1| + |1⟩⟨0| couples the two protected words directly. On their
span the dissipator vanishes. The state becomes cos(t)|0⟩ − i sin(t)|1⟩
and transfers perfectly at π/2. This Hamiltonian violates the spectator
assumption. A tensor product of simultaneous single-site X flips has
the same desired endpoint in the noise-free case, yet its continuous
generator Σ X_i takes a different path. Treating the final unitary
alone as the implementation hides this difference.

## Six sites, duration π/2 and total edge weight 5

| Generator | Graph | Population ceiling | Simulated f | Simulated P |
|---|---|---:|---:|---:|
| Σ X_i | Unit chain | 0.90826 | 0.08231 | 0.02976 |
| Σ X_i | Ring, weight 5/6 | 0.85949 | 0.07797 | 0.02527 |
| Direct coupling | Unit chain | outside assumptions | 1 | 1 |

For the two local drives E = 6π. Their ceilings apply to all controls
with the same budget and no direct matrix element. The simulations use
one pulse each. No tightness claim or ranking of optimal controls follows.
The ring suppresses unwanted parity terms more quickly at fixed edge
weight budget, and gives a stricter transfer ceiling.

## Verification boundary

[Lean](TransferPurity.lean) checks the spectator obstruction, graph rate
lower bound, current estimates, integrated inequality and population ceiling
given the balance and dissipation hypotheses. [MasterFlow](MASTER_FLOW.md) now derives both
from matrix evolution in Lean for general diagonal readings. Identifying
the ordered drive budget with the endpoint sum here remains on paper. The finite examples
are numerical checks. Run atlas/check-transfer-purity.sh and
python3 -B -m unittest atlas.test_transfer_purity. The independent six-site
matrix exponential uses uv run --with scipy python -B atlas/check_transfer_six.py.
