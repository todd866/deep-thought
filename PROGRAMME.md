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

[Every site moves and a signal still never arrives](atlas/FAIR_ORDER.md)
On a bipartite lattice a balanced order can confine each reversible
register's entire history to its initial neighbourhood. For finite
reversible machines one finite word nevertheless forces every reachable
answer to appear after any past. The order of interactions matters.

[A reversible calculation that tells time](atlas/BRANCH_TIME.md)
In a binary tree of three-state reversible gates, correctness tests
on two and four input bits force a rhythm at every depth. Occupancy
at heights 1, 2, 4, 8 and so on gives successive bits of the elapsed
update count. The tree supplies a delay through locality. Synchronous
updates are still assumed.

[When saving memory forces one late answer](atlas/FINISH_TIME.md)
With no deadline, the smallest reversible device can be forced to
finish all runs together, or to delay exactly one. The distinction
depends on which input shares the blank input's answer. If that
answer is unique, even a larger device with unequal finishing times
must preserve both input and elapsed age until completion.

[When a visible finish forces a hidden clock](atlas/RECORD_FIT.md)
If every preparation must leave a blank display at the same step,
the hidden state determines both input and age during the wait.
Allowing a blank answer can save one state per waiting step at the
cost of that common clock. A matching theorem gives the minimum
memory for an arbitrary family of equal-length records.

[A blank display can conceal any permutation](atlas/ERASE_AGE.md)
At the minimum state count, a reversible machine that resets every
input to one symbol for H steps must distinguish all inputs again at
step H+1. Any permutation can appear. For an arbitrary visible rule,
that one extra reading per preparation identifies the entire minimum
machine up to renaming states.

[What does one unused choice cost?](atlas/ORBIT_CLICK.md)
An optional intervention at any lap can require most of the state
space of a fully reusable machine. A reversible click must preserve
distinct histories even when all future readings agree. We give the
exact minimum and a machine attaining it.

[The cost of remembering what would have happened](atlas/ORBIT_MACHINE.md)
An autonomous machine can replay a permutation forever by storing
only the cycle its input visits. A dial that can move the register
to any other value forces retention of the entire program. Both
state costs are exact, including the observable clock period.

[One clock trace, every permutation of a finite register](atlas/AREA_PROGRAM.md)
Ordinary reversible moves can execute any permutation of a protected
register at the exact storage bound. With two planes, choosing where
the moves occur changes the computation while leaving the direction
sequence and every clock reading unchanged.

[How much memory can stay hidden from a shared clock?](atlas/AREA_RESET.md)
Below twice the minimum state count, one fixed excursion before and
after a history removes all extra distinctions at equal displacement
and area. At twice the minimum a private bit can survive every future
input. An explicit seven-state instrument needs eight moves to clear
its extra record while preserving area parity.

[Many independent planes force one shared clock](atlas/AREA_PLANES.md)
A single divisibility test on the sum of signed areas in d planes
needs exactly m^(d+1) states. At that minimum a unit square in any
plane performs the same internal update, with period m. Two devices
can implement this clock while storing different facts about position.

[A one-bit question forces a reversible clock](atlas/LOOP_AREA.md)
A recorder sees compass moves and must say at home whether signed
area is divisible by m. Exactly m² states are needed. At that minimum,
every correct deterministic recorder uses inverse moves and each unit
square advances a hidden clock of period m. One extra state permits
erasure.

[A permanent switch carries a clock](atlas/KNOT_REGISTER.md) gives the
converse connection. If a display changes once and keeps its new value
forever under reversible evolution, the full state distinguishes every
age since the switch. A reversible tree writes the same bit in both
directions from a special preparation. The preparation supplies the
origin, while the law leaves the orientation open.

[Permanent writes without a preferred direction](atlas/CUT_ARCHIVE.md)
uses a walker that swaps bits with the edges of a tree. On a three-way
tree one quarter of the steps cross an edge exactly once in a two-sided
history. Keeping a growing archive reliable requires an increasing
margin. The model gives the exact threshold and a reversible logic gate.

[What gives a reversible memory a direction?](atlas/MEETING_CELL.md)
Three writers can store a complete triple in eight states. A cell
that must signal missing inputs and update one sensitive output under
arbitrary revisits needs 27. Restricting arrival symbols orders the
sets of occupied slots by inclusion. Allowing blanks back in removes
that order. Three independent lattice walks give a conditional example
where shared records persist without simultaneous arrivals.

[Can local records agree on a direction?](atlas/SHARED_ARROW.md)
Shared slots give a counting preference for aligned local writes.
With two slots per neighbour, a symmetric equilibrium gives over 68.8%
agreement at long distances on the cubic lattice and 50% on the square
lattice. This uses consistent comparisons around loops. Independently
varying the comparisons makes agreement along a single path decay.

[Distant memories can agree and then reverse](atlas/EXCHANGE_PULSE.md)
removes the private markers. The cubic agreement bound survives for
decided readings. A reversible update implements NOR. Delaying one
observer by a single update makes opposite directions more likely.
Spatial agreement alone cannot sustain a cumulative direction.

[Two resetting memories can run a reversible program](atlas/EXCHANGE_ROTOR.md).
Two disjoint edges are necessary and sufficient for a particular
signed tick. The fastest clock repeats three visible states while the
underlying memory needs at least six. A reversible tape retains one
payload per circuit. The initial orbit selects which way the program runs.

[A distant edit can stop a perfect clock](atlas/PULSE_RIGIDITY.md).
One permanently exact three-step rhythm forces the same period throughout
a finite connected component. The phases can differ. A one-trit edit
at a leaf can spoil the rhythm after an arbitrarily long identical
record. Exact maximum-rate clocks become exponentially rare on long
paths under uniform admissible preparation.

[A local clock inside a disordered network](atlas/PULSE_WALL.md).
At half the maximum rate, two alternating boundaries protect a
reversible program from arbitrary legal exterior preparations. A finite
patch sustaining this particular boundary rhythm on a simple integer
lattice needs at least three dimensions. A unit cube suffices for one
boundary. The complete clock pattern persists in both directions, so
its stability leaves its formation unexplained.

[Can a finite reader outgrow a fault?](atlas/LOCAL_REPLAY.md)
A positive-probability fault at a fixed offset can recur with positive
lower frequency. On the exchange graph, a finite local preparation
cannot guarantee eventual fault-free operation for every exterior
unless that same local test already passes from the beginning.

[A switch with a first moment](atlas/PULSE_WAKE.md). On a prepared
infinite chain, changing one older bit leaves the present layer
unchanged. A two-edge reader is off throughout the past and on forever
from step six. It can start a reversible program. The travelling pulse
keeps the age of the preparation recoverable. A dead end forces a
second flash and breaks this solution.

[Can any finite inspection certify permanence?](atlas/PULSE_ECHO.md)
Every finite sequence of site queries on the permanent switch, even
chosen adaptively in both time directions, also fits a periodic source.
With a bound on the depth there is a sharp deadline for the local light
to reveal the difference. The source repeats exactly while a separate
reversible tape keeps advancing.

[Can a clock tell a computer which way to run?](atlas/PULSE_DIRECTION.md)
Two preparations agree on every blank and every comparison across
all source sites and times. A fixed coupling that reads one absolute
phase bit drives a tape two cells in opposite directions. Reversing
the source alone undoes the computation. Symmetric preparations give
zero mean drift even after selecting runs by the complete light history.

[How much of a reversible clock must a computer see?](atlas/PULSE_ENDS.md)
Without a preferred bit label or starting instant, a signed count
requires access to both ends of the exchange network. A comparison
of two sites suffices to drive a reversible tape. With full access,
the possible parity terms involve an odd number of sites at each
boundary and an even number in the interior.

[When the wire remembers](atlas/PULSE_RELAY.md)
A local reversible relay compares the ends of a path in exactly
⌈D/2⌉ updates. Starting empty, its wires clear after two traversals
of their loops exactly when the two endpoint histories repeat.
A single marked slot changes the repeated program count while the
entire clock trajectory stays fixed.

[How much memory can a passing signal write?](atlas/PULSE_TRAIN.md)
Starting from empty wires, two laps of binary input can write any
of 3^N memories, where N is the clock period. For depth two and above
only six phases affect the entire future command history. Each of the
729 histories is therefore compatible with 3^(N−6) memories, even
after a common further write followed by quiet playback.

[A clock in a single wire](atlas/WIRE_CLOCK.md)
One bit per update recovers all N stored ternary values in two
aligned laps. With the launch origin unknown, every nonconstant
occupancy trace supports an eight-phase clock. Two laps are necessary
and sufficient for that guarantee. The clock can tick with no program
commands, and the program can run with constant occupancy.

[How long was the silence?](atlas/WIRE_EVENTS.md)
A reader records only changes in a row of adjacent wire slots. With
fewer than N slots even an infinite record can hide a difference of one
update. With all N, exactly 2N arrivals suffice in the worst case to
recover the full occupancy cycle, including every silent wait. One
arrival short, the possible nonzero waits in ambiguous records are
exactly the divisors of N−1. Yet no intrinsic clock shared by all these
records can advance by one phase per change.

[One bit to measure a pause](atlas/WIRE_FLAG.md)
A reader watching all N slots needs only one retained bit to report
how many updates a full row concealed. A moving vacancy tells it when
to read the answer. Exactly N further arrivals are necessary in the
worst case, even for the parity of the wait. The memory requirement
excludes the current row, the change detector and the output.

[Can the reader itself run reversibly?](atlas/WIRE_REVERSIBLE.md)
The same one-bit latch detects changes and measures pauses on raw rows.
With a common initial state, finite permutation memory cannot resolve
an instantaneous ambiguity permanently. When the whole row has N slots,
reversible readers need N−1 extra fixed phase samples for both outputs.
Flip the flag and the ordinary latch corrects it in at most N raw
updates. The reversible extension preserves the error indefinitely.

[When does a corrected error come back?](atlas/REPAIR_ARCHIVE.md)
An autonomous reversible reader can hide one flip anywhere in 28
updates with exactly 29 hidden states. At that minimum a flip on
the first update must reappear on the next clean update after the
window. A prepared two-sided tape can hide every finite history.

[Can a clock prepare its own memory?](atlas/REPAIR_CLOCK.md)
A four-phase clock can protect a flag against one flip in 28 updates
using 110 hidden states. At this minimum the next clean update reveals
whether a flip occurred in the first four ticks. The unique ready state
lies on a clean four-cycle that no outside state can enter unaided.

[What does it cost to arrive ready?](atlas/REPAIR_ENTRY.md)
With 204 states the same clock can end its first clean lap away
from the blank. It takes 410 states to enter the exact blank from
a mismatch. The device can generate that mismatch on step 29 and
return on step 30. Under stationary sampling, such starts occur
at most once per 30 steps, even with unlimited hidden memory.

[Who gets to use a reversible clock?](atlas/REPAIR_ACCESS.md)
Two devices agree on every protected trial. In one, 30 of 820 full
configurations ever reach a ready start. In the other, all 820 do.
One cycle attains the optimal access probability for every waiting
time. Allowing the observer to keep the initial phase changes the
bound and removes its dependence on the clock period.

[What does the complete clock record leave open?](atlas/REPAIR_PROBES.md)
All 820 configurations can pass in front of an observer and still
leave every one of 28 repair responses undetermined. The same flag
and phase record admits all 2²⁸ response profiles. Exact certification
in this family takes 28 physical flips even with adaptive testing.
No external reset is needed.

[Can a clock conduct its own test?](atlas/REPAIR_OBSERVER.md)
A reversible controller schedules the 28 probes by counting only
clear outputs. It needs 4,066 states when readings begin after the
first update, or 4,067 when the initial display must also be distinct
from success. These are exact bounds for this schedule and counting
rule. Neither display permanently records a new verdict.

[How long can a reversible device keep its first answer?](atlas/FIRST_VERDICT.md)
Every minimum recorder counts recurrences of the first verdict while
ignoring silence and competing verdicts. For a budget of ten appearances
of either answer, 41 trials of at most eleven inputs certify retention
on arbitrarily long allowed streams. That inference holds at 21 states
and can fail at 22.

[How long can a recorder hide a failure?](atlas/VERDICT_DEPTH.md)
With s spare states, testing up to s+1 interruptions suffices for
arbitrarily long allowed histories. A family of reversible recorders
fails at the last possible input. The bound concerns trial length.
The number of trials grows much faster.

[One preparation for an entire reversible experiment](atlas/VERDICT_RETURN.md)
A controller can run all 482 memory trials on the same device, using
forward inputs alone. The first blank can be misleading. Counting
returns to blank restores the exact hidden preparation on a passing
audit, even though the observer cannot recognise that state directly.

[A lasting memory whose display keeps changing](atlas/KNOT_WINDOW.md)
allows one error in every H readings for H ≥ 3. Any three consecutive
readings recover the original bit. At the minimum of H+1 register
states, every transition reduces to the same cycle and a fixed point
after relabelling. One more state allows an arbitrary second message
in the timing of the errors.

[Which recordings reveal direction?](atlas/KNOT_ARROW.md) A light that
marks a single state of a stationary finite Markov chain hides direction
at every length. On one five-state example, two lights each shine 40%
of the time. Four frames yield 50% and 60% optimal playback guesses.

[Three readings](atlas/TWO_MARK_ARROW.md) at chosen times witness
any detectable reversal asymmetry when the light marks two states.
[Higher orders](atlas/MARK_ORDER.md) can hide direction from every
sample of r observations. With independent coin statistics up to that
order, the least hidden state count allowing a direction is 2r.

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
