# Which mathematical worlds can sustain a convention?

Our working conjecture is that the geometry of admissible observations constrains which conventions can persist across many interacting oscillatory degrees of freedom. We want to understand why the particular layer of codes we observe could arise in our universe. Both the infinite-dimensional description and its relation to code formation require independent justification.

## 1. Map a specified piece of mathematics

A map needs to say what its points, coordinates and identifications mean. For a finite complex K, a point of the present model assigns a bit to each codimension-one simplex. A prescribed top cochain b demands δx = b. Relabelling by z takes x to x + z and b to b + δz. The class of b in top cohomology detects existence. For a solvable b, the solutions are a translate of the kernel of δ. They can therefore contain motion invisible to the tests.

A second description starts with a family of binary observations on a nonempty set. Two observations induce the same partition precisely when one is a fixed flip of the other. The theorem `Conventions.gluing` proves that a faithful family of marks with the specified parity relations exists exactly when the corresponding incidence system has a solution. It quantifies over the supplied cuts. The mathematical work of finding appropriate cuts for a real system remains.

This gives two routes into the companion projects. Physics asks which microstates a finite observation identifies. The arts project asks when communities with independent names can keep their comparisons consistent. A binary partition can be determined while its naming and the compatibility of names across sites remain open.

## 2. Build altered worlds

Vary one feature at a time. Change the seam at fixed charge, move the charge at fixed incidence, puncture a closed complex, then vary the space available to each local state. A graph of proof dependencies alone cannot see a change from odd to even charge.

In the countable tower the law is

    x(n) = 2 x(n+1) + b(n),   b(n) ∈ {0,1}.

Every finite collection of equations has a solution in natural numbers. An infinite solution exists exactly when the prescribed bits are eventually zero. In particular, b(n) = 1 forever forces the initial register to be at least 2ᴺ − 1 for every horizon N. No natural number does that. Each longer experiment is allowed to choose a different starting register.

Replace the finite binary representation of each natural number by an unbounded stream, with the same low-bit and right-shift conditions. Now every b has a solution and every register is forced to be its corresponding tail. The all-ones stream is a simple example. This contrast exploits the noncompact discrete register domain. It gives no counterexample to compactness for finite alphabets with closed local constraints.

## 3. Separate compatibility from selection

The first dynamical test is deliberately weak. The reversible update x ↦ x + v preserves all checks of a realised world exactly when v has zero parity on every tested boundary (`Conventions.locks_iff`). Applying it twice returns to the initial state. This proves that some motion can be invisible to a register. It supplies no attraction mechanism.

A prospective experiment should use the following order.

1. Specify interactions, boundary conditions and perturbations without fixing a token-to-action dictionary. Define distinguishable physical regimes by incompatible actions under an external loss before looking at any readout.
2. Fit finite truncations of an oscillator model. Record the active dimension, frequencies, phase differences and coupling strengths. Check sensitivity to increasing resolution and to loss of degrees of freedom through synchrony.
3. Independently construct matched complexes from local interactions. Freeze the extraction rule before testing a held-out trajectory. Compare the observed gluing with charge permutations and seam changes at matched local cost. Include ordinary linear algebra, graph connectivity and synchrony as competitors.
4. Test whether the obstruction predicts failure of a stable shared readout beyond these controls. Measure the fraction of initial states reaching one, recovery after a perturbation, and persistence after coupling changes. A zero obstruction only permits a readout.
5. Test code formation separately. Look for different conventions across runs, a physically realised adaptor, maintenance of readers by the system, and selection stabilising inherited conventions. A fixed dictionary, an imposed phase split, a sensor trace or simple synchrony cannot supply this evidence.

If the apparent topological advantage disappears under those controls, narrow the claim. If success depends on a particular truncation, there is no demonstrated infinite-dimensional limit. No observation of our universe or new classification theorem is claimed by the synthetic examples.

## Related work

The tetrahedral parity example is a Tseitin contradiction on its dual graph. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Tseitin.html) formalises the graph result. [Dinur, Filmus, Harsha and Tulsiani](https://doi.org/10.4230/LIPIcs.ITCS.2021.38) study cohomological parity instances and lower bounds for Sum-of-Squares. [Ó Conghaile](https://doi.org/10.4230/LIPIcs.MFCS.2022.75) studies cohomological refinements of local consistency. Our finite solver uses ordinary elimination over F₂. A lower bound for a particular hierarchy does not imply a lower bound for Lean.

One sharp control is already proved in `Conventions.uniform_pulse_iff`. Start from a solution of a nonempty system with d+1 terms per law. Flip every variable at once. The assignment remains a solution exactly when d is odd. This is a local arity effect. It does not depend on the global topology and therefore cannot count as evidence for a topological selection mechanism.
