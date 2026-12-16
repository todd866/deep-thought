# How much can bounded rotors hide?

Choose a sign for each of infinitely many rings. Each ring contains a different odd prime number of rotors. No rotor needs to run faster than three turns per unit time on the unit input cube.

Two facts hold together.

* For one shared, nonzero drive, watching the real component of **every** labelled rotor at **every** real time gives exactly the same history for all sign choices.
* Changing even one sign changes the way the full response groups inputs together. **No homeomorphism of the entire input space** can carry one partition to the other, even if we discard the names of the outputs.

Each binary string gives a separate choice, so there are uncountably many. The underlying state space is the same countable product of circles in every case. The distinguishing structure is a partition of that space obtained by varying the inputs. The recorded trajectory is only one experiment.

## One ring

Let L be the ring length, with inputs $y_0$ through $y_{L-1}$ in turns. The speed of rotor i is twice its own input minus the next input. The closing rotor has speed

    2 y_last − s y₀,      s = +1 or −1.

At speed v the phase evolves as z(t) = exp(2πivt) z(0). Every update is a rotation with inverse obtained by reversing time. The difference between the two closing speeds is twice the first input, up to sign. Thus the full phases agree for both choices, at every integer time and every starting phase, whenever y₀ is a multiple of a half. A quarter at the first input separates them in a single return.

For the continuous experiment set the last input to zero and all others to one. Start all phases at 1. The rates are L−2 copies of 1, then 2, then either −1 or +1. The closing real component is cos(2πt) in both cases. Its imaginary component at time 1/4 is −1 or +1. This explains how a record can be arbitrarily long and exact while a single new measurement settles the question.

The [rotation laws](CycleDrive.lean) and [continuous observation test](CycleObservation.lean) are separate from the topology argument. Keeping only real components is a specified observation. Physically erasing information requires a model of memory.

## Why changing coordinates cannot remove the difference

At time one, lifting the inputs by whole turns has no effect. Write xᵢ = exp(2πiyᵢ). The [one-return map](CycleBlock.lean) on the input circles sends x to a vector of phase multipliers F(x). To have F(x) = 1 we need

    x_next = xᵢ²,        x₀^(2^L) = x₀^s.

For example, length three forces x₀⁷ = 1 in the positive ring and x₀⁹ = 1 in the negative ring. The first coordinate determines the others. The many-to-one map from inputs to multipliers is a different map from the reversible update of phases at fixed input. The sign of a cycle already survives ordinary vertex switching in [signed graph theory](https://people.math.binghamton.edu/zaslav/Tpapers/npc.pdf#page=2). The following test permits arbitrary nonlinear homeomorphisms mixing all rings.

1. Group inputs together exactly when F has the same value. A continuous transformation f that stays inside every group must have the form f(x) = zx for a fixed z with F(z) = 1. Indeed, f(x)/x varies continuously and every one of its coordinates takes values among finitely many roots of unity. The input space is connected.
2. Given a ring length p, ask whether there exists such an f that moves a point and whose 2ᵖ-fold iterate equals f. This question refers only to the partition and continuity. It is unchanged by a homeomorphism carrying one partition to another.
3. For a translation the test asks for a nonidentity z in the kernel fixed by 2ᵖ-th powering. A positive ring of length p supplies one. In any different positive ring, the period under squaring must divide two distinct primes and is therefore one. A negative ring of length L has an ordinary return after 2L squarings. The same exclusion works for p distinct from L because p is odd. For p = L a point would have to be its own inverse and fixed by repeated squaring, forcing it to be 1.

Thus the test recovers exactly one sign. See [periods](CycleOrders.lean), [the product construction](CycleTower.lean), [constant displacement](CycleRigidity.lean) and [classification](CycleTopology.lean). The test iterates a mathematical symmetry. The physical clock runs separately.

### Negative controls

Run `python3 -B models/cycle_check.py`. The entries count solutions on a grid of denominator 2ᵖ−1, including the identity. The [tests](test_cycle_check.py) also enumerate all grid vectors in small cases and cover 288 combinations of lengths, probes and signs.

| Ring | Test p | Solutions | Interpretation |
|---|---:|---:|---|
| Positive, length 3 | 3 | 7 | Sign detected |
| Negative, length 3 | 3 | 1 | Identity only |
| Positive, length 9 | 3 | 7 | A composite length contaminates the test |
| Negative, length 5 | 2 | 3 | The even prime also permits a false positive |

## What finite resolution adds

Fix a continuous sensor on the joint phases, using the product topology and any metric output space. Choose an error allowance ε > 0. By [compactness](ObservationTail.lean), some finite prefix of rings suffices to determine the output within ε. Keep this prefix fixed. All possible continuations now give pairwise readings within ε for **all** common starting phases, inputs and times. Their response partitions remain distinct. This result is uniform over the controls. The prefix depends on the sensor and ε.

## Energy assumptions

We report classical kinetic energy divided by 2π², so each contribution is inertia times squared turns per unit time.

* **Fixed drive across scales.** Split inertia 2⁻ʲ equally across ring j. All drives with absolute inputs at most one have total energy at most 18. The continuous experiment has energy strictly above 2 and at most 4, independent of all signs. Inertias tend to zero. See [CycleEnergy](CycleEnergy.lean).
* **Unit inertia.** Give every rotor inertia one and multiply the test input in ring j by αⱼ = 2⁻ʲ/Lⱼ. The real histories still agree and the kinetic energy is the same finite positive number for every sign sequence. The missing component reaches unit magnitude at t = 1/(4αⱼ). On a bounded interval |t| ≤ T it has magnitude at most 2πTαⱼ, so any positive absolute tolerance hides a sufficiently long tail. The total inertia is infinite. See [CycleHorizon](CycleHorizon.lean).

The first bound covers all bounded drives. The second covers one specified drive. Neither experiment assigns a heat cost to reading, maintaining or resetting a record. The construction prescribes the rings and the code. It leaves open how an evolving physical system could select either.

## How many signs does a longer record reveal?

In the unit-inertia experiment, observe the sine component of every closing rotor over [0,T]. Allow an independent absolute error of at most ε per reading. Two assignments are compatible if at least one recorded history could have come from either assignment. For 0 < ε < 1, [CycleCapacity](CycleCapacity.lean) proves three facts.

1. At each finite T there is a finite k. Two assignments are compatible exactly when their first k signs agree. This gives 2ᵏ distinguishable classes.
2. For an error allowance $\varepsilon=\sin \theta$ with $0<\theta<\pi/2$, ring j is visible exactly when $2\pi T\alpha_j > \theta$. At equality the closed error intervals touch, so the test cannot guarantee the sign. Every fixed sign is eventually visible.
3. Doubling the window increases k by at most one. A signal on ring j+1 can be reproduced on ring j in at most half the time, because $2\alpha_{j+1} \le \alpha_j$.

**A counterexample to a universal rate.** Choose any m ≥ 1. Slow the first m rings to the rate of the slowest among them, leaving all other rates alone. [CycleBatch](CycleBatch.lean) proves this cannot increase any ring's kinetic energy. At error 1/2, let T be one twelfth of the common period. Until T the all-zero sine record fits every assignment. At 2T the first m sine readings are ±√3/2, so one simultaneous reading recovers all m signs. The real histories still agree throughout.

For example, choose initial lengths 3, 5, 7, 11. Their original periods are 3, 10, 28, 88. Grouping all four gives period 88. For the same error allowance the number of distinguishable four-bit patterns goes from 1 at T = 22/3 to 16 at 2T = 44/3. The starting window grows with the group size. This construction delays earlier information. It creates no new signs and supplies no universal information rate.
