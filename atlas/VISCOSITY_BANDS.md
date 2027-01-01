# How many independent outcomes can one flow preparation encode?

**Exactly 35 at 1% relative viscosity tolerance over a twofold range.** Write any string of 35 zeros and ones. There exists one smooth, compactly supported, divergence-free initial velocity on $\mathbb R^3$ for that string. Prepare it again for each experiment and choose the viscosity to select the entry.

* A zero gives a global strong solution of the unforced equations.
* A one gives a first singularity at time between $3/4$ and $5/4$, within distance $1/2$ of the origin in the chosen units.

The guarantee applies to the entire closed error band around each setting and to one common positive-radius ball of solenoidal $H^3$ perturbations of that preparation. The same 35 settings work for every string. Different strings may require different initial fields. No further force is supplied.

[Lean derivation](ViscosityBands.lean) · [reproduction script](check_viscosity_bands.py) · [related amplitude question](RAY_OBSERVATION.md)

## Why the limit is sharp

Give each index a compact set of possible viscosities, with a common positive lower bound. **Every binary table is realisable exactly when those sets are pairwise disjoint.** For a particular table only opposite labels have to be separated.

Necessity follows from the maximal evolution in the [upstream definitions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/WholeSpace/Formulation.lean). At a shared viscosity, the same initial field would have both a finite maximal time and a global continuation. Even a single shared endpoint rules out opposite answers.

Sufficiency uses the much stronger part of the [OpenAI viscosity prescription](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/WholeSpace/FirstSingularities.lean#L49-L66). Let $K$ be the union of the one-bands and $G$ the union of the zero-bands. The theorem accepts an entire compact $K$ and a disjoint closed $G$ bounded away from zero. Prescribe the constant event $(1,0)$ on $K$ with tolerance $1/2$ in $\sqrt{|t-1|}+\|x\|$. To allow an all-zero word, add one extra point below every band to $K$. This is a deduction from the released theorem. It requires no additional construction of a singular solution.

For nominal viscosity $x\in[1,2]$ the actual viscosity ranges over $[0.99x,1.01x]$. Two different answers at $x<y$ require $y/x>101/99$. Two exact calculations settle the count.

1. Choose $x_i=(10203/10000)^i$ for $0\le i\le34$. The largest centre is below two and all bands are separated.
2. A 36th independent setting would require 35 gaps and a ratio strictly above $(101/99)^{35}>2$.

Only the **centres** must lie in the stated range. In general, for $m\ge2$ settings, relative tolerance $0\le\eta<1$ and centre range ratio $R$, the sharp criterion is

$$
\left(\frac{1+\eta}{1-\eta}\right)^{m-1}<R.
$$

Multiply the gap inequalities for necessity. For sufficiency use geometric spacing with ratio $R^{1/(m-1)}$. This last generalisation is a written argument. Lean checks the abstract disjointness criterion and the concrete 35 versus 36 result.

## What the information belongs to

A repeatable preparation can specify $2^{35}$ different response tables. Any summary that must correctly predict the answer for any subsequently supplied index needs at least 35 bits in the worst case for a fixed-length binary record. Otherwise two strings share a record and disagree on some query. The chosen index itself can be sent in six bits. One run returns one binary label.

The result measures variation across experiments. It gives no count of independent modes evolving inside a single cascade. It supplies no efficient preparation method, uniform energy budget, useful numerical perturbation radius or reliable laboratory detector of blowup. The theorem concerns specially prepared continuum solutions. A finite-resolution measurement could miss even a mathematically prescribed event.

## Reproduction and scope

The source imports the implementation of `prescribe_first_singularities` directly at [openai/math a2bbc6f](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185). The [upstream scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/388.md) describes the larger result. Use Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and the matching FirstSingularities module already built. From the prebuilt Lean project run

~~~sh
python3 -B /path/to/atlas/check_viscosity_bands.py /path/to/openai-math/lean
~~~

The script checks two source digests, all 595 pairs with rational arithmetic, the eight Lean theorems with warnings as errors and their axiom reports. The reports contained only propext, Classical.choice and Quot.sound. This checks the deduction in the compiled environment. Hashes do not authenticate compiled dependencies. A separate review of the underlying PDE formalisation and its physical interpretation remains necessary.
