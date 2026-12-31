# Deep Thought

**How much of a mathematical world can you change without changing what any one observer sees?**

Deep Thought studies the high-dimensional topology of mathematical structures. It sits alongside [nine-fourths](https://github.com/todd866/nine-fourths) (physics) and [42](https://github.com/todd866/42) (arts and social structures). The name comes from Douglas Adams. An answer can be perfectly correct while the question still needs work.

**New here?** Start with [Dimensional Unification](https://github.com/todd866/dimensional-unification). It explains the idea behind this work in plain words and lists the related repositories.

Work in progress on the wider programme lives in the [Workshop](https://github.com/todd866/workshop).

A proof can be true and still support the wrong intuition about a system. Lean checks the statement we gave it. To test the inference we make from that statement, we build two worlds that agree on the observations and ask whether they disagree on the prediction.

## How many dimensions does a model of a singular flow need?

[One flow, two different answers](atlas/PROFILE_WIDTH.md) studies the proposed Alpöge–Buckmaster profile. A fixed list of velocity pictures can suffice at fixed accuracy. Reproducing the changing shape of the velocity gradient demands more patterns, even when the model learns from the entire trajectory. The cost depends on whether the observer knows where to look.

## What happens just before a viscosity change causes breakdown?

[Counting waves near breakdown](atlas/VISCOSITY_EDGE.md) fixes the flow preparation and varies only viscosity. Given one failing run, smooth runs approaching the highest failing viscosity need increasingly many Fourier waves to capture half the peak enstrophy. A shrinking profile shows why that count can grow even when the shape stays simple.

## How much can a smooth fluid hide?

[The cost of a fluid forecast](atlas/VISCOUS_FORECAST.md) counts the extra bits a camera needs when it averages away one direction. In a smooth shear the worst-case cost grows as the inverse square root of viscosity, even with a fixed error tolerance and all initial Fourier powers known.

## Can a clock keep a direction after replacing its whole memory?

[A clock that learns from its own swaps](atlas/WIRING_VOTE.md) uses a thermal collision and recent history to choose which neighbours exchange. On the same four-turn task, a short extension of the memory loses a competition while a longer one wins. Even the complete stationary film of the wiring hides the direction of heat flow.

## What changes between ticks?

[The geometry between ticks](atlas/GROWING_CLOCK.md) gives a reversible system that revisits every finite wiring of a countable set of sites while a clock always sees the same connections. A second example shows how the order of two hidden turns can flip the next bit. A thermal model asks how a clock can grow from zero active cells.

## Can a clock learn which events to remember?

[Shared timing](atlas/SHARED_TIMING.md) lets two banks of switches choose how far back to look. In the reversible model, enough energy storage allows complicated agreements to occupy almost all the operating time. The selected rule drives a clock through a long orbit. An independent replay with the same heat input loses the effect.

## How often must a fluid record be refreshed?

[A plane through the fluid](atlas/PLANE_READOUT.md) can carry a full movie of independent values from one initial preparation. In the quadratic model, reading that movie amplifies noise exponentially. A matching construction shows how often fresh input is needed for reliable data transport with polynomial gain.

## Can two invisible signals produce a visible matrix product?

[Motion below the resolution limit](atlas/HIDDEN_PRODUCT.md) places two inputs in the fine scales of a three-dimensional fluid. A coarse detector recovers their product from the quadratic response at a positive delay. The construction and a matching bound connect the two nine-fourths exponents under stated calibration assumptions.

## Can remembering help a system keep remembering?

[A reader that protects its own history](atlas/MEMORY_UPKEEP.md) uses its recent writes to charge a weight that protects the memory itself. In the fixed-rule model, sampling one event too soon changes the mean lifetime from exponential growth with storage to a bounded interval.

## Can a visible wave gain or lose energy with the same measurements?

[Same visible flow, opposite energy changes](atlas/HIDDEN_STRESS.md) gives smooth periodic flows with identical averaged velocities, energy spectra and dissipation at one instant. Eight visible waves admit all 256 patterns of growth and decay. Measuring how two hidden velocity components vary together fixes the initial forecast.

## Can a clock lift a weight by remembering its past?

[A clock and a weight](atlas/HISTORY_LIFT.md) uses the last four writes to recover a bias from a stream that looks completely random. Even a device with the entire stream and an independent replay of the clock faces a bound on what it can lift. The proof of the bound allows infinitely many hidden degrees of freedom.

## Can a reader form if each partial connection costs heat and does nothing useful?

[Four contacts that only pay together](atlas/FOUR_CONTACTS.md) starts with every contact disconnected. One at a time, they can form a link that lets the clock read its last four events. The model gives a range of prices where fewer changes of rule pay for the search and upkeep. A separate test checks whether the clock actually remembers.

## Can the same history sustain one clock and destabilise another?

[One more write of delay](atlas/CLOCK_DELAY.md) compares two clocks that record exactly the same bits and exchange the same heat. At a delay of three writes, one rule can protect itself. At four, none can. The population learns which function reads its recent history while its connections keep changing.

## Can a clock use the order of its own rewiring?

[A reversible event archive](atlas/EVENT_ARCHIVE.md) lets two clocks with the same wiring and heat transfers step in opposite directions after two swaps in different orders. The writer uses spent observations. For a billion binary events in this model, one extra bit of memory cuts the required clean input per write from over a billion bits to 50.

## Can a clock create the conditions that keep it running?

[A clock that protects its own rule](atlas/SELF_WIRED_CLOCK.md) feeds its current answer into the next round of observations. The population can keep the rule while every connection changes. Cutting that feedback can destabilise the clock even when the heat path and every four-wire distribution are preserved.

## Can one clock teach another to keep a different rhythm?

[The five-wire relay](atlas/FIVE_WIRE_RELAY.md) links two populations. Either rule learned by the first gives it a six-step return. Which one it learns can steer the second toward a common return of 6, 21 or 31 steps. Any four of the five control wires have exactly the same joint distribution in both cases. The note shows what the shared signal changes and how much observation the guarantee costs.

## Can a population learn to keep time without testing for a clock?

[Learning the wiring of a clock](atlas/WIRE_SELECTION.md) starts with random connections. A reversible exchange favours agreement on paired inputs. In the eight-address model, every five of the six input bits look random together. The relationship across all six lets the population select a rule that returns the register after five net steps. The note gives the exact reliability threshold and a control with the same heat flow.

## Can the same memory and heat drive different clocks?

[Eight sites and a clock](atlas/CUBE_CURRENT.md) gives a reversible population that keeps a rule while every physical memory bit changes. Only one in 35 ways of addressing that population gives the reader a five-step return for every starting register. The note includes the proof, a failed wiring and the cost of making the memory reliable.

## How fast can a tissue make a shared decision?

[The timing window](atlas/COHERENCE_SPAN.md) compares two ways to read a passing wave. When a whole region must act together, late arrivals shorten its shared window. Cells that read on local arrival have the full window. Nine Lean proofs check the timing model. Whether developing tissues use either rule remains open.

## Can two players lose a joint ability while each looks unchanged?

[The magic square](models/SQUARE.md) gives a controlled test. With the measurements fixed, coupling a third register to the shared state can lower perfect play to two wins in three. Every local answer distribution stays the same. [Changing the strategy](models/REPLAN.md) recovers a quantum advantage whenever any two branch states in the register still overlap.

## Can an answer change and change back?

[One reversible excursion](models/REGISTRATION.md) changes yes to no and back to yes. Every carrier finishes where it started. A single comparison halfway through records the difference. If the measurement also overwrites the carriers, we can bound how much information must survive elsewhere for the whole process to remain reversible.

## What can a faster decoder miss?

[One sensor takes eight readings](models/ARRAY.md) on a reversible four-site ring. With the sensor fixed, the 256 starts produce just 16 distinct records. Move it one site halfway through and it distinguishes all 256 on the same ticks. For a pair of starts the fixed sensor confuses, the move restores all the statistical information about how often each is prepared.

[Allow one report to be wrong](models/READ_ERRORS.md). At a slower cadence, twelve readings leave at most three possible starts per transcript, yet no nonconstant decision is guaranteed across all transcripts. A thirteenth reading can protect one bit or a whole four-bit snapshot, depending on how the reader chooses its site.

[Allow the array itself to change](models/KICKS.md). Three adjacent copies of each symbol protect it for two ticks. At tick three two different messages can produce exactly the same final state. With the same number of copies, spacing them apart restores recovery at any chosen finite delay.

## Can a single trace reveal high-dimensional structure?

[Turn one input dial at a time](models/PHASE.md) and watch one output pointer. Even with countably many inputs, the complete trace determines the whole winding class of any continuous readout. Those windings set a sharp limit on how well **any** continuous readout in the class can resist simultaneous phase shifts. Yet a joint interaction can remain invisible throughout the scan and reverse the answer on a different input.

If the readout respects multiplication, the same trace determines its value everywhere. The [finite checker](models/PHASE.md#try-an-ambiguous-record) tests which winding numbers fit noisy samples when the unwrapped motion is bounded.

## What can a perfect score miss?

[One real number can encode every phase in any finite test](models/ORBIT.md). On the full circle every continuous scalar encoder confuses two opposite phases. A finite scan bounds the noise needed to expose the problem. For a restricted set of starts, the question turns on which whole orbits the set contains.

## Does a larger system hold steadier?

[Four binary phase locks](models/LOCKS.md) can protect 16 patterns against a drive of 0.25 with total feedback 1. Eight can protect 256, but only up to 0.125 on each channel. If the disturbance moves the whole array together, one measured reference cancels it. In a single snapshot of eight binary phases, using one as a reference leaves 128 distinguishable patterns. Independent reading errors of 45° can make any two words look alike.

[After the writer disconnects](models/RETENTION.md), a connected memory with recurrent invertible dynamics can lose any pair of marks under small repeated errors. Another invertible memory holds a bit indefinitely under errors up to 1/4. The difference is recurrence. A finite checker emits Lean proofs for individual pairs.

## Can a reversible system write a record?

[One circular dial](models/COMMIT.md) starts at a known position and moves continuously in response to an unknown direction. A single final reading must confuse some pair of opposite inputs. Two readings suffice. Let the pointer tilt out of the plane and a single reading suffices again. All three experiments keep the input intact.

Give the same dial access to a sequence of hidden directions. After 2N + 1 exact readings our protocol recovers exactly N directions. Every finite record still leaves an infinite torus of possibilities. The entire infinite record identifies the initial state.

## How much topology can one record hide?

Two readings start at 7 and −3. Watch just their signs. The second turns positive at tick two and both stay positive forever. In [one reversible system](models/SCATTER.md), the initial states consistent with that record contain a copy of **every separable metric space**. They share the same exact visible past and the same total squared amplitude. Every future reading stays at least 1/5 from zero.

Recording the actual values reveals one real parameter per tick in the constructed family. Even then, for each such history, fixing the initial cell budgets leaves [exactly a Cantor space of possibilities](models/ScatterExact.lean). Each hidden cell has one independent sign that the instruments never see.

### Can the hidden loops actually unwind?

Keep the exact history and the same total squared amplitude. [Measure each incoming and outgoing pair together](models/PAIRS.md). One exact scan leaves an infinite torus with an independent winding count for every pair. Repeat the scan one tick later and an exact match to the reference leaves only binary choices. Give the second scan any positive uniform absolute error allowance and infinitely many independent windings survive.

[Give both scans the same error allowance](models/PRECISION.md). At one pair, a full turn is impossible below 15/1024, possible and protected from 15/1024 up to 1/32, and continuously shrinkable at 1/32. The infinitely many distant windings in the previous experiment can unwind together once both allowances are positive.

[Try a contradictory scan](models/PAIR-AUDIT.md). Every proper subset of the readings has a complete reversible explanation. All of them together have none. The checker finds the conflicting measurements and tests how much error would allow them to coexist.

### What if we know only the total budget?

Keep both exact readings for all past and future ticks. [The record itself sets a minimum budget](models/INVERSE.md). At that minimum the complete state is unique. At any higher total, the compatible set is contractible and still contains a copy of every separable metric space. In the dial experiment, measuring the squared amplitudes of the first N incoming cells splits the possibilities into exactly 2ᴺ connected pieces. Fixed absolute measurement error eventually allows distant signs to change continuously.

[Try the finite checker](models/INVERSE.md#try-a-short-record) to find the first impossible tick, the minimum squared amplitude and the range of exact next readings.

## Can a perfect record miss a topological difference?

**Yes, even with bounded speeds.** In [a system of coupled rotor inputs](models/CYCLES.md), each ring stores a sign in its closing connection. Watch the horizontal position of every rotor, continuously and exactly, during one specified experiment. All sign choices give the same record and use the same finite kinetic energy. Observe the vertical position at a chosen time and the sign appears.

Changing one sign changes which inputs give the same response. Lean proves that even an arbitrary continuous, invertible change of input coordinates with continuous inverse cannot make these partitions match. The distinction concerns the full response to possible experiments. One perfect record need never expose it.

At fixed measurement error the [number of readable signs](models/CYCLES.md#how-many-signs-does-a-longer-record-reveal) depends on how fast the rings run. One schedule reveals at most one more sign when the observation window doubles. Slowing the early rings to a common rate lets any chosen finite number appear together, without increasing kinetic energy.

## How much winding can an irreversible record hide?

Fix a continuous sensor and any positive tolerance. In [a countable system of reversible rotors](models/README.md#an-entire-history-at-finite-resolution), **uncountably many different winding patterns can stay within that tolerance for all time**. All use the same finite energy under a specified drive. Changing a rotor's direction or renaming the rotors cannot explain the differences. A sensor aimed at a chosen rotor can reveal the hidden bit.

Even for one rotor, [a finite adaptive test](models/README.md#one-rotor-without-a-grid) gives no upper bound on winding if each binary reading clears its threshold. A known range changes the answer. Ten suitably chosen readings can recover one of 1,024 consecutive values. These are theorems about an observation model. The physical cost of the apparatus remains open.

## A smooth twist that every separate loop misses

Imagine choosing a clock face at every point of a square whose opposite sides are glued. Crossing the horizontal seam rotates the hand by a whole turn times the height. Crossing the vertical seam leaves it alone. The corner rules agree. Along each smooth closed trip we can choose a smooth hand that obeys those rules. Yet no single continuous choice works everywhere.

[Lean checks the seam equations](models/TorusTwist.lean) and their higher-dimensional versions. The difference is the order of the choices. Giving each trip its own solution is weaker than finding one solution that serves every trip.

## What grows with the observation window?

The physical population, the number of constraints that register together, and the independent variations visible in a record can grow at different rates. We study all three. In [one exact model](RegistrationHorizon.lean), doubling the number of fresh attempts buys one additional relative bit at median reliability. In [another](models/HorizonCounts.lean), individual visits have exactly the same distribution but repetitions buy no extra depth. [The smooth examples](models/README.md) show what can remain hidden even with an entire time history.

## An experiment in four dimensions

Take two copies of a triangular grid. At one seam, either exchange the sheets or stay on the same sheet. Suspend the resulting complex twice. Mark the same two 4-simplices in each construction. Give every tetrahedral face one bit. Each 4-simplex demands odd boundary parity if marked and even parity otherwise.

| Property | Exchange sheets | Preserve sheets |
|---|---:|---:|
| Connected | Yes | Yes |
| Face counts, dimensions 0 through 4 | 22, 130, 324, 360, 144 | 22, 130, 324, 360, 144 |
| Betti numbers over F₂ | 1, 0, 0, 2, 1 | 1, 0, 1, 4, 2 |
| Global assignment | Exists | Impossible |
| Certificate | 12 bits set | 72 equations cancel to 0 = 1 |

The difference is **where the two defects can cancel**. With the seam closed on each sheet, one can sum the equations on one suspended sheet. Every variable occurs twice and exactly one mark survives. Moving both marks to that sheet restores consistency without changing a single Betti number.

The suspensions are singular. Their face counts match, but some vertex links differ. [The atlas](atlas/README.md) describes the construction and controls. Python builds the complexes and computes homology. Lean checks the resulting incidence equations, assignments and obstructions. The translation from a triangulation to those equations is tested separately.

## Further questions

| Question | Start here |
|---|---|
| Can local labels agree globally? | [Worlds.lean](Worlds.lean) proves cancellation and invariance under changes of labels. [Conventions.lean](Conventions.lean) connects partitions, gluing and reversible two-phase dynamics. |
| Which further measurements do the observations determine? | [Calibration.lean](Calibration.lean) proves that a parity is identifiable in a feasible world exactly when every change preserving the observations preserves that parity. The [solver](atlas/calibration.py) returns a certificate or a pair of witnesses. |
| What survives a change in dimension? | [Suspension.lean](Suspension.lean) proves that lifting a parity system and its query through any finite number of suspensions preserves every possible answer. |
| Can the training record identify which rule was chosen? | [Selection.lean](Selection.lean) proves a finite symmetry test. If relabelling permutes the starting states, preserves the record and translates the selected label, every label occurs equally often even after filtering on that record. |
| Can every finite test pass even if no global object exists? | [Tower.lean](Tower.lean) proves an exact criterion for a countably infinite family and shows what changes when the state space is completed. |
| Does a Lean theorem have any inputs? | [DeepThought.lean](DeepThought.lean) examines elaborated binder types, opens nested structures, and checks certificates for witnesses or contradictions. [The benchmark](BENCHMARK.md) compares approaches on matched examples. |

The [research programme](PROGRAMME.md) distinguishes mathematical possibility, dynamical selection and the emergence of a code. The last two are open questions.

## Reproduce

With Lean 4.36.0 through Elan and Python 3.10 or later, run from the repository root.

```sh
./test.sh
python3 atlas/atlas.py --max-dim 4 --certificates
```

The core uses Lean and the Python standard library. The test script checks the proofs, exercises the detector, tests the atlas and calibration solver and three scanner regressions, generates twelve Lean examples in `.build/Atlas.lean` and checks them. Inspect `.build/results.json` for the five conflicting sets of laws and seven positive controls. A normal Lake build covers the library alone.

To read a trusted, already compiled Lean project with a matching toolchain, run the following after building that project in its own checkout.

```sh
python3 scan.py sample /path/to/lean-project --only MyLibrary
```

The scanner imports compiled modules, which can run code. Use only trusted projects. It writes to `private/sample.json` here and leaves the target alone. A result concerns the imported snapshot. The report records object hashes and flags missing objects and source files newer than their objects. A clean timestamp check cannot establish build provenance.

## What a result means

For the outer telescope of `∀ x, H x → C x`, the detector asks whether it can prove `∀ x, H x → False` or exhibit arguments that refute that claim. It never needs to inspect how the original proof was written. A theorem over an empty domain remains valid. Intentional impossibility theorems are useful.

A witness establishes one joint input. It leaves open whether every parameter value works, the conclusion is informative, the formalisation captures its intended meaning, or a physical system ever reaches that input. Failed search is **unknown**.

## License

Code and proofs: [Apache 2.0](LICENSE).
