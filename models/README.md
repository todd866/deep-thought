# How much winding can a record hide?

A reversible flow can wind many times between records. The answer depends on which measurements we allow and how precisely we can compare them. The [bounded-speed rings](CYCLES.md) show how even an exact continuous trace can miss an entire binary family. The results below examine finite resolution, adaptive experiments and changes of sensor.

[The magic square](SQUARE.md) puts a reversible register between preparation and play. The overlap of its possible states controls the score of two players whose separate answer distributions never change. [Optimal classical games with private messages](SQUARE_PRODUCT.md) exhibit high-dimensional holes in the set of vulnerable histories even at identical scores.

[A reversible clock](CLOCK_GAME.md) can reveal the order of a block of answers while every one-entry deletion hides it. The win record stays identical for any duration.

[What changes between two answers?](REGISTRATION.md) compares retaining a measured value with overwriting it. It gives a reversible path with a change of verdict, a lower bound on hidden storage, and a ring in which a constant reading can hide motion forever.

[One moving reader](ARRAY.md) recovers a reversible ring on the very ticks where a fixed reader misses an entire cycle of the recoded state. On the infinite line a permanently silent reader coexists with infinitely many distinct global returns to every bounded window.

[One wrong bit](READ_ERRORS.md) asks which decisions remain recoverable under an adversarial report error. A four-site reader can preserve one bit or four bits on the same clock, according to whether it aims the last measurement using the earlier replies.

[A physical disturbance](KICKS.md) can leave an entire stream recoverable only by an infinite tail test. On the integer line the geometry of three copies determines whether a finite reader can recover each requested symbol.

[Reversible agreement](SCATTER.md) studies a different question. Fix a single dynamical law and vary the hidden starting state. A single sign history admits an embedded Hilbert cube. With the cell budgets fixed, each corresponding exact analogue history leaves a Cantor space of compatible states.

The [inverse problem](INVERSE.md) gives the whole set of compatible states for each total and a [finite record checker](record_audit.py). The same perfect record can leave one state, a contractible set or a Cantor space, depending on the additional measurements.

[Paired measurements](PAIRS.md) give a countable product of circles after one exact scan and Cantor space after two consecutive exact scans of the reference state. Every positive uniform absolute error allowance on the second scan preserves infinitely many winding counts.

[Two imperfect scans](PRECISION.md) give a different answer. A loop of compatible states appears at one error threshold and can shrink away at another. At most two of the specified coordinate angles beyond the first two pairs admit continuous sections at the same uniform tolerance. A concrete setting attains two.

[Reversible recording](COMMIT.md) compares a single circular dial with a spatial pointer and with repeated readings. It also gives the sharp error for a noisy horizontal coordinate accompanied by one exact bit.

[Phase memories](LOCKS.md) separate the number of decisions protected against independent disturbances from the cost of a shared phase shift. [Durable records](RETENTION.md) ask how long a terminal state identifies a disconnected source after repeated perturbations.

[One pointer and infinitely many dials](PHASE.md) recovers the winding class of a continuous readout. It gives the best possible tolerance to a simultaneous angular shift, a counterexample to exact reconstruction, and a [rational checker](phase_audit.py) for finite traces.

[Admissible starts](ORBIT.md) characterise which phase shifts force a response on a restricted set. The [paired scan](phase_pairs.py) tests the effect of finite precision. A [periodic record](PeriodicRecord.lean) can determine the position within a turn while losing the turn count. [ClockFloor](ClockFloor.lean) tests what an asymptotic time bound says about a single input size.

## One return

Give a phase a whole number n of turns as a transverse coordinate y runs from zero to one. Along an excursion of duration t its rotation is

    z ↦ exp(2π i n t y) z.

At a fixed real lift of y this is smooth, one-to-one and reversed by changing t to −t. At integer times it respects the identification y ≡ y + 1. The time-one rotation is the seam in [TorusTwist](TorusTwist.lean). An integer n labels the gluing of a circle phase over a torus. A continuous change of phase reference over the same base relates two such rules exactly when their integers agree. This is the precise equivalence used here. We do not classify arbitrary manifolds up to homeomorphism.

Every smooth lifted loop with integer winding admits its own smooth phase choice. For n ≠ 0 no continuous choice works simultaneously on the whole base. In a real lift, taking the two routes around a square produces a discrepancy of 2πn. The proof uses the continuous lifting theorem for the circle and checks the seam equations directly.

## An entire history at finite resolution

[WindingWindow](WindingWindow.lean) takes a countable family of rotors. Choose a continuous sensor of their joint phases, with values in any metric space, and an absolute tolerance ε > 0. Its input has the product topology. The sensor may depend on every rotor. It can also report a finite vector of readings.

**For that sensor and tolerance there is a family indexed by all infinite binary strings whose readings stay pairwise less than ε apart.** This holds simultaneously for every time, every common starting configuration and even separate choices of time and transverse position on each rotor, shared by the systems being compared. One reference history therefore fits them all within the error allowance. This is a worst-case bound. Independent random errors could permit additional statistical inference. A thresholded real sensor gives identical bits wherever that reference clears the threshold by at least ε.

The proof uses compactness. Two configurations agreeing on a sufficiently long initial segment must have close readings. Otherwise take a convergent subsequence of the first configurations in a sequence of counterexamples. Their partners converge to the same limit in every coordinate, contradicting continuity. We keep this finite segment fixed and vary the remaining pairs of rotors.

For each pair j, the two channels i = 2j and 2j+1 receive coefficients 2 and 3 in either order. Their positive winding numbers are the assigned coefficients times 2ⁱ. The intervals [2·2ⁱ, 4·2ⁱ) are disjoint across i. The set of absolute winding numbers alone therefore identifies all the choices, even if the rotors are permuted or their directions reversed.

At unit drive, assign rotor i the inertia 2⁻ʲ/(13·4ⁱ). In units of 2π², the pair costs (2² + 3²)·2⁻ʲ/13 = 2⁻ʲ in either order. The sum is exactly 2. This assumes arbitrarily small inertias and arbitrarily fast rotors. The cost is for the unit drive only. The theorem leaves dissipation, control and the cost of reading open.

**A separating experiment.** Aim a new sensor at channel i = 2j in a variable pair. Start at phase 1 with y = 1 and wait $2^{-(i+1)}$ time units. The two answers are +1 and −1. A device that can freely change which channel it magnifies has more power than the fixed continuous sensor above. The theorem gives a different family for each tolerance. It does not promise equality of all exact measurements.

## One rotor without a grid

[WindingRecurrence](WindingRecurrence.lean) allows arbitrary real probe times, locations and initial phases. For any countable list of probes and any target n, a single sequence of windings tending to positive infinity approaches the target readings coordinate by coordinate. No continuous finite upper estimate can be correct on all attainable phase records, even if continuity is required at only one such record.

The argument takes two increasingly distant terms of a convergent subsequence of rotations in a compact product of circles. Their quotient approaches the identity. The finite case is related to [Dirichlet’s simultaneous approximation theorem](https://doi.org/10.1017/S0004972700023224). The proof here gives no rate of return.

A binary policy may choose each new experiment from all earlier replies. Follow the path of the target. If each of the first k replies avoids a threshold tie, arbitrarily high windings give exactly that k-bit transcript. The matching winding can change with k. This is weaker than one alternative matching the whole infinite record.

| What the instrument knows | What it can establish |
|---|---|
| An exact phase at an irrational y, at time 1 | [Every winding is distinct](WindingExact.lean). Two binary probes can also test a chosen candidate, but both target readings lie exactly on the threshold. |
| A band of q consecutive integers, q > 1 | [One phase reading](WindingBandwidth.lean) at y = 1/q, time 1, distinguishes all candidates exactly when the maximum error is below 1/(2q) turns. At equality adjacent candidates share a midpoint. |
| A band of 2ᵏ consecutive integers | [k binary probes](WindingBinary.lean) suffice. Cancel the known lower bits and halve y at each step. Every ideal real part is ±1. Additive readout error below 1 preserves the answer. Resets, time and position are exact. |
| A separate adversarial timing error at each sample | At y = 1 the [sharp tolerance](WindingJitter.lean) to fit any phase is half a period for n ≠ 0. Gaps larger than a full period preserve order. A common offset preserves relative phase. |
| One constant clock rate per candidate, within ε of 1 | For 0 < n ≤ m, [complete phase histories](WindingClock.lean) at y = 1 can coincide exactly when m−n ≤ ε(m+n). Requiring the same nonzero rate rules out distinct n and m. |

**How long can a false match last?** At y = (√5−1)/2, from phase 1 and at consecutive positive integer times, windings 0 and 6,765 first differ in their binary readings at sample 3,782. For the 200th Fibonacci winding they first differ after more than 10⁴¹ samples. Run `python3 -B models/first_flip.py` for the exact integers. The [tests](test_first_flip.py) check the formula against a direct quadrant calculation. This illustration uses integer arithmetic separately from the Lean proofs.

## A regular grid for arbitrarily long records

On a grid y = a/q, read at integral intervals. Let a binary sensor return true on the closed right semicircle. Even if all initial phases are available, two windings give identical records **if and only if they agree modulo q**. At one initial phase this equivalence need not hold. The converse uses the freedom to rotate the starting probe.

For q = 10, windings 0 and 1,000 agree at every grid point for every integer time. At y = 1/2,000 and initial phase 1, one step gives phases 1 and −1. This is a change of measurement. Waiting longer on the original grid never supplies it.

* [TwistRecord](TwistRecord.lean) proves smooth evolution, reversal, the congruence rule for full phases, unbounded ambiguity and a separating fractional time.
* [WindingTest](WindingTest.lean) proves the same rule for the binary instrument, the numerical example and the matrix generalisation. For a coupling matrix A, every integer entry is identified modulo q. Continuous changes of phase reference over the fixed base require equality of the whole matrix.
* [WindingTower](WindingTower.lean) proves the countable version. Each read can take the product of any finite set of phases before applying the bit test. Given any proposed sequence of upper bounds, an inequivalent sequence can exceed every bound and give the exact same readings from the same starts. All grid resolutions together distinguish any two fixed windings.

## Where information is lost

[CommitTape](CommitTape.lean) advances a two-sided binary tape alongside an invertible hidden update. It reports the current tape bit XOR the current phase test. Changing the phase can change the commit while keeping the tape fixed. Advancing the full state is bijective. The observer who retains only the future stream drops one bit per step. Any fixed tail has exactly 2ⁿ possible prefixes of length n. Full recovery needs at least that many auxiliary storage states. The bound counts possible histories. It assigns no distribution or heat cost.

The tape is an explicit model of retained information. The observer's loss is a many-to-one projection. Physical erasure would require specifying a memory device. The winding result holds even if the tape is supplied in advance and held identical, including the all-zero tape.

## Can infinitely many hidden turns fit in a finite energy budget?

[WindingWeights](WindingWeights.lean) adds a conditional mechanical model. Choose the probe y = 1/q, one return per time unit, and hidden winding qkⱼ on rotor j. The rotor makes kⱼ whole turns per unit time. Divide classical rotational kinetic energy by 2π² to obtain the sum of Iⱼkⱼ², where Iⱼ is the moment of inertia.

* With Iⱼ ≥ c > 0 and budget E in these units, at most E/c rotors can have nonzero hidden integer turns simultaneously.
* Take Iⱼ = 8⁻ʲ and kⱼ = ±2ʲ. Each channel contributes 2⁻ʲ. The sum is exactly 2. Each infinite sign sequence gives a different gluing under the stated equivalence. All have the same grid records and energy at this probe.

The second example allows arbitrarily fast motion and arbitrarily small inertias. These are assumptions. The energy calculation applies to the specified simultaneous drive. It gives no uniform budget for all possible probes. Neither heat production nor the work of control and readout is modelled. [Bennett](https://www.cs.princeton.edu/courses/archive/fall04/cos576/papers/bennett73.html) gives a classical reversible computing construction. [Sagawa](https://arxiv.org/abs/1712.06858) distinguishes logical reversibility, thermodynamic reversibility and heat.

## What can a longer window reveal?

[CoherentPairs](CoherentPairs.lean) gives a different example. In a frame moving with a common carrier, pair j has opposite smooth phase excursions of magnitude at most ε, with 0 < ε < π/2. The bit chooses which label takes the positive excursion first. Its signed excursion is ±ε sin(πt/(4·2ʲ)). A labelled threshold sensor fires for the first time at 2ʲ. Exact infinitesimal angle measurements would see the sign sooner.

All finite prefix means lie along the carrier at magnitude at least cos ε, independently of every bit. At fixed t their magnitude tends to one as the number of pairs grows. Along the growing windows Tₘ = (4/3)·2ᵐ the first m+1 pairs instead have magnitude cos(ε sin(π/3)) < 1. Holding time fixed while enlarging the system changes the limiting question.

[PairCapacity](PairCapacity.lean) counts the full labelled threshold histories by time 2ᵏ. Independent choices permit 2ᵏ⁺¹ histories, meaning 2 raised to the power k+1. Tying every bit to a single choice permits two. The aggregate trace and the possible histories at any one pair are identical. This counts accessible binary choices, with no probability assumption. The bits exist at the outset and the carrier is prescribed. The example does not derive spontaneous synchronisation.

[HorizonCounts](HorizonCounts.lean) instead counts the chance of hitting a particular d-bit pattern. At 2ᵏ fresh uniform attempts with k ≥ 1, the probability reaches one half exactly when d ≤ k. Identically repeating one uniform draw permits only d ≤ 1, despite identical single-visit marginals. These two counting problems use different experiments.

Finally [HiddenFlow](HiddenFlow.lean) gives two smooth, collision-free flows with identical time maps **and full Jacobians** on every parameter coordinate hyperplane. Away from the hyperplanes and at positive initial odds, their bounded readouts tend to opposite endpoints. This holds for almost every parameter under Lebesgue measure. A single positive-time probe off the hyperplanes distinguishes the flows.

## Checks

Use the repository's Lean toolchain and a prebuilt mathlib. The tested mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With mathlib and its dependencies on `LEAN_PATH`, run `sh models/check.sh` from the repository root. It compiles these modules with warnings as errors and inspects the axioms of each public theorem. The core library remains independent of mathlib.
