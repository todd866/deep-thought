# What mathematical structures does a universe need to experience time, retain memory and perform computation?

Deep Thought studies which parts of this question can be expressed and checked
in Lean. We start with observable distinctions. A clock must distinguish ages,
a memory must preserve a distinction across changes, and a computation must
use those distinctions to produce a specified update. These are operational
tests. Whether change itself supplies the ordering that makes them possible
is a separate open question.

The [clock](atlas/CLOCK_STARTS.md), [memory](atlas/CLOCK_MEMORY.md) and
[register](atlas/CLOCK_GATE.md) results give a first joint constraint. Under
stationary sampling, perfect clock availability forces recurrence on a
schedule. At the exact limit a current reading can identify a successful
start. A fully occupied finite register updated without error by a fixed rule
on that schedule must evolve by a permutation. Each assumption matters.

[Event balance](atlas/EVENT_BALANCE.md) removes the regular schedule. On a
single directed history we can count how often an apparently irreversible
update must draw on preparation, unrecorded changes or errors. The order of
instructions can carry computational information even when their durations
are absent.

[Direction from records](atlas/ARROW_WINDOWS.md) asks what remains when a
strip of observations has two unlabelled ends. In a reversible binary shift
register, a known update rule can identify direction after three extra
observations. If the rule is itself unknown, a mirrored rule fits the
opposite direction at every length.

[Route dimension](atlas/ROUTE_DIMENSION.md) measures how many independent
answers different histories can leave available after the same visible
return. A specified reversible program can retain those distinctions while
leaving open how the sequence of inputs was selected.

[Shared offsets](atlas/SHARED_OFFSET.md) separate possible outputs from
reliably selectable messages. [The six-site witness](atlas/PAIR_WITNESS.md)
tests a related question in a quantum model. Does an apparent loss of
collective structure persist when the readout keeps complementary pairs?

[Quadratic phase averaging](atlas/QUADRATIC_FILTER.md) gives an explicit
six-site readout that retains phase information across a change in genuine
multipartite entanglement. No proper subsystem can read that phase. A clock
would additionally require a physical law that advances it.

[Graph dephasing](atlas/GRAPH_DEPHASE.md) compares two mechanisms that
produce identical uninterrupted evolution at the level of the averaged
state. A reversal reveals whether hidden frequencies persisted. The
minimum cut sets the slowest unwanted decay rate.

[Rewriting a protected bit](atlas/TRANSFER_PURITY.md) links that cut to a
limit on local computation under fresh phase noise. A local field can advance
a relative phase while preserving purity. Moving population between the
protected words needs intermediate coherences or direct collective coupling.

## Which mathematical worlds can sustain a convention?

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

## What does a stable sign actually establish?

The [reversible line](models/SCATTER.md) separates three claims. A strict initial majority can become permanent agreement. A controller can also encode any infinite sign sequence at vanishing margins. Finally a finite loop can mimic agreement for an arbitrarily long window and then break it. Each experiment supplies the sign test. None explains why a physical system maintains a reader for that test.

For a proposed code, vary the reader, the precision and the return path separately. Compare the entire set of possible hidden states before and after each change. A space embedded in that set gives a lower bound on the possible complexity. An exact classification also requires an argument that the construction exhausts the alternatives. On the line, [classifying the same exact history](models/INVERSE.md) with a total budget alone gives a contractible space whenever the total exceeds the minimum. Adding all the incoming cell budgets in the dial experiment leaves a Cantor space. The distinction survives some measurement errors and disappears under others.

## Related work

The tetrahedral parity example is a Tseitin contradiction on its dual graph. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Tseitin.html) formalises the graph result. [Dinur, Filmus, Harsha and Tulsiani](https://doi.org/10.4230/LIPIcs.ITCS.2021.38) study cohomological parity instances and lower bounds for Sum-of-Squares. [Ó Conghaile](https://doi.org/10.4230/LIPIcs.MFCS.2022.75) studies cohomological refinements of local consistency. Our finite solver uses ordinary elimination over F₂. A lower bound for a particular hierarchy does not imply a lower bound for Lean.

One sharp control is already proved in `Conventions.uniform_pulse_iff`. Start from a solution of a nonempty system with d+1 terms per law. Flip every variable at once. The assignment remains a solution exactly when d is odd. This is a local arity effect. It does not depend on the global topology and therefore cannot count as evidence for a topological selection mechanism.

## The boundary of a coherent system

Let the observation period help define the system. Fix the candidate assemblies, observer, alignment test, required dwell and reliability before measuring reach. At horizon T, which assemblies can register together, which can register again, and how many independent choices survive? Report size, the number of independent constraints, and any covariance-based estimate separately. A larger set of histories has more room for variation. A specific dynamical law may still restrict those histories to a small family.

For each proposed reading of a proof, name the observations, the prediction and the allowed interventions. Seek two smooth systems with identical records and different predictions. If they exist, identify an additional observation that distinguishes them. In dynamics, check behaviour away from the observed trajectory and under perturbations. In topology, check whether separately valid local choices can coexist. In physics, specify the source, equations of motion, boundary conditions and units before identifying a mathematical effect with a force.
