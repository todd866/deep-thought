# No upper bound from a finite band of harmonic means

Suppose we know the entire histories of E exp(ijΦ(t)) for 1 ≤ j ≤ K
on [0,T], T > 0. Here Φ = k·θ modulo 2π, k_i = ±1, and the initial
angles are independent uniform. These data can [lower-bound](COHERENCE_CAP.md)
a momentum range. Even with an arbitrarily small positive angular speed
cap, they cannot in general upper-bound peak or mean conjugate momentum
amplification, or the total correlation of the final angles.

## Exact counterexample

Compare stationary angles with the autonomous flow

    θ′ = −(g/(dn)) k sin(nΦ),    Φ′ = −(g/n) sin(nΦ)

for g > 0 and integer n > K. Shifting the initial collective angle by
2π/n translates its entire solution by 2π/n. Thus every measured
complex mean equals itself times exp(2πij/n) and vanishes at every
time. All proper instantaneous coordinate marginals stay independent
uniform by the conditional translation argument in [Reversible beat](REVERSIBLE_BEAT.md).
This argument concerns joint phase harmonics and proper coordinate
marginals. A Fourier mode in the full angle vector also vanishes unless
its index is a multiple of nk, by translation symmetry.

Put Z = exp(inΦ), b = tanh(gt/2). Then Z′ = g(1−Z²)/2, hence
Z(t) = (Z₀+b)/(1+b Z₀). The hidden harmonic at index n has
mean b, by averaging the convergent power series over Z₀. For a lifted
angle the displacement is −2 arg(1+b Z₀)/n, strictly less than π/n
in magnitude. The speed is at most g/n. Pick g first for any desired
amplification at T and then increase n to meet both speed and displacement
budgets. The velocity gradient along Φ has magnitude as large as g.
No shared gradient or spatial bandwidth bound is imposed.

For the cotangent lift, the momentum multiplier parallel to k is

    q = 1/(∂Φ(t)/∂Φ₀) = |1+b Z₀|²/(1−b²)
      = cosh(gt) + sinh(gt) cos(nΦ₀).

Its maximum is exp(gt) and its mean is cosh(gt). At least half the
population has q ≥ cosh(gt) for t ≥ 0. The angular total correlation,
defined as relative entropy to the product of instantaneous marginals,
is E log q = 2 log cosh(gt/2) nats. The log identity follows by averaging
the series for log(1+b Z₀). This is neither a pair correlation coefficient
nor a heat cost. All three quantities grow without bound as g increases.

The [bounded Hamiltonian construction](BOUNDED_BEAT.md) works on the
prescribed finite window. For initial momentum radius r choose flat
radius r exp(gT). A phase reflection sending Φ to π/n−Φ reverses time
with p fixed. The volume-preserving extension can therefore be reversible,
autonomous and bounded below for each example. No single common momentum
budget is claimed across the family.

## Already visible nonzero histories

Let ρ_t be any smooth strictly positive normalised collective density
path on a compact time interval with ρ₀ = 1. Densities here are relative
to normalised circle measure. Choose 0 < a < min ρ_t and a smooth
parameter s(t) ∈ [0,1) starting at zero. Add

    ρ̃_t(x) = ρ_t(x) + a (P_{s(t)}(nx) − 1),
    P_s(u) = (1−s²)/(1−2s cos u+s²).

This stays positive, has unit mean and agrees on all harmonics below n.
At zero angle its final density tends to infinity as s(T) tends to one.
The mean inverse Jacobian ∫ρ̃_T² also diverges, since it is at least
a²(1+s²)/(1−s²) by geometric series. The angular entropy relative to
uniform diverges too. For |u| ≤ 1−s the kernel is at least 1/(2(1−s)).
The corresponding phase set has normalised measure (1−s)/π, giving a
positive mass with diverging log density. Elsewhere x log x ≥ −1/e.

Each such path is realised by the inverse cumulative lift at each time
as in Coherence cap, with a time-dependent canonical extension. This
changes the velocity law. The added component is not assumed to be
advected by the original flow. The small speed guarantee above concerns
the autonomous zero-record family only.

## A second observation of the same member

For the autonomous example, record the paired first-harmonic statistic

    D(t) = 1 − E cos(Φ(t)−Φ₀).

At rest this is zero. For t > 0 it is strictly positive because only the
finitely many equilibria have zero displacement, and the displacement
is less than π/n. In fact, for uniform initial phase,

    2b²/(π² n²) ≤ D(t) ≤ π²/(2n²).

For the lower bound the chord |Z(t)−Z₀| is at most n times the absolute
phase displacement. Its mean is at least b by the mean shift. Use
Cauchy–Schwarz and 1−cos x ≥ 2x²/π² on [−π,π]. The upper bound uses 1−cos x ≤ x²/2. Thus exact
paired observations detect the difference even at the fundamental
frequency, while the signal can still fall below any fixed error budget.

This also explains why the example coexists with accurate transport
reconstruction. Coupling each angle vector to its own launch bounds W₂
by π/(n√d), while relative entropy and momentum sensitivity can grow.
The metric chosen for a record determines which discrepancies matter.

## Verification boundary

[Lean](HiddenHarmonic.lean) verifies cancellation for a periodic weighted
integrand via shifted integrals, the speed bound, peak algebra, paired
chord identity and sign inequality. The flow, entropy, lifting and
nonuniform path arguments are paper proofs. [Tests](test_hidden_harmonic.py)
check trajectory inversion, quadrature, the paired statistic and the
Fourier support of a nonuniform example.
