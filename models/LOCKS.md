# How many independent decisions can oscillators protect?

Eight binary oscillators can store 256 patterns against a known phase reference. With an unknown common rotation they can distinguish 128. Give each reading a separate angular error of up to 45° and even two chosen patterns can become indistinguishable.

These numbers concern one snapshot. Keeping the phases near the chosen states over time takes a separate calculation.

## One oscillator can serve as a reference

Each bit puts a point at 0 or π on a circle. At readout the entire array has turned by an unknown angle. A word and its bitwise complement now describe exactly the same set of pictures. Compare each point with the first by taking their dot product. Its sign tells whether the bits agree. This recovers every bit relative to the first.

[LockCode](LockCode.lean) proves that a code works exactly when its relative words are distinct. With d + 1 oscillators the maximum is 2ᵈ messages. Fixing the first bit at zero attains it. Using one oscillator this way gives up one bit regardless of the size of the array.

Now let each reading, including the first, have independent angular error of magnitude at most e. Here independent means any combination of allowed errors is possible. No probabilities enter.

* **Below 45°** each pairwise error is less than 90°. Every dot product keeps its original sign. Every code that worked at zero error still works.
* **At or above 45°** choose any two words. Rotate the first by +45° and the second by −45°. Wherever two bits agree, undo both rotations locally. Wherever they disagree, add another 45° in the direction of each rotation. The two points coincide in both cases. Even a reader with access to every sine and cosine cannot tell which word was sent.

[LockResolution](LockResolution.lean) proves this threshold for every nonempty finite array. Adding more binary copies cannot repair that worst case. A trusted reference, a temporal history, restricted error correlations or a different phase alphabet changes the experiment.

## Holding a pattern after preparation

Consider d phases measured against a reference. Bit zero starts within π/4 of zero and bit one within π/4 of π. Use the same second-harmonic feedback for either bit. For channel i the phase θ obeys

    θ′ = u(t) − gᵢ sin(2θ),       |u(t)| ≤ ε,       gᵢ ≥ 0.

A reader sees the terminal phases and knows the elapsed time. Require recovery of all 2ᵈ patterns at every future time for every differentiable trajectory satisfying the bound. The initial command is unavailable after preparation.

**With total gain at most K the exact condition is d ε ≤ K.**

| Channels | Patterns | Total gain K | Largest guaranteed drive ε |
| ---: | ---: | ---: | ---: |
| 4 | 16 | 1 | 0.25 |
| 8 | 256 | 1 | 0.125 |
| 8 | 256 | 2 | 0.25 |

[LockBarrier](LockBarrier.lean) shows that when ε ≤ gᵢ the phase stays in its starting band, including at equality. The cosine has the correct sign and magnitude at least √2/2. For a weak channel set v = ε − gᵢ > 0. The allowed drive v + gᵢ sin(2vt) carries zero to π at time π/v. A stationary one at the same time gives an identical terminal state. Other channels can stay fixed. [LockBudget](LockBudget.lean) proves that no decoder can save this allocation. Give each channel gain ε to attain the bound.

[LockSharing](LockSharing.lean) allows the corrections to depend on the whole state and vary in time, with sum of absolute values at most K. Under a simultaneous positive push ε on every phase the sum of the unwrapped angles grows by at least (d ε − K)T over time T. Keeping all those angles in bounded intervals still requires d ε ≤ K. A moving code might remain readable even while that sum grows.

## Does redundancy help?

Suppose some channels have gain below ε. A reader sees the full terminal phase vector at a known time. Compare two candidate words under the same feedback law. Each candidate can have its own admissible disturbance history.

* If at most s channels are ever driven in each history, the words can meet at some common time exactly when they agree on every channel with gain at least ε and differ in at most 2s positions. For three weak copies, 000 and 111 therefore remain distinct when s = 1.
* Allow the drive to move between channels while affecting just **one at a time**. Now the words can meet exactly when they agree on every channel with gain at least ε. The three copies can all be flipped in succession. Any code supporting all-time recovery must already identify its messages from the protected coordinates alone.

[LockPulse](LockPulse.lean) and [LockTurn](LockTurn.lean) move a phase through a half-turn using the polynomial 3u² − 2u³ on a slot of length L. The speed vanishes at both ends. For a weak channel, L ≥ 2π/(ε − gᵢ) suffices for the required drive to stay within budget. Each completed phase stays at the other equilibrium under zero drive. [LockRoving](LockRoving.lean) assigns disjoint slots, and [LockFixed](LockFixed.lean) proves both tests. The construction needs time. No intermediate reader repairs the copies.

The [numerical tests](test_lock_roving.py) integrate across the entire schedule and compare the fixed-set result with exhaustive binary error sets. The [winding experiment](PHASE.md) separately varies several inputs at once to test an observer's response.

## What if the whole system moves?

[LockRelative](LockRelative.lean) lets a reference r start at zero and follow any differentiable path. Apply the same velocity r′ to every channel and couple the feedback to the difference θ = y − r. Reading r and y together recovers exactly the earlier problem. Only the residual drive counts against the budget. Hide r and a shared half-turn can carry all zeros onto a stationary array of ones at time one, even with zero residual drive.

The dynamic threshold concerns a drive in radians per unit time. The snapshot threshold concerns a reading error in radians. The dynamic result assumes an observed reference and exact terminal measurement. It quantifies over admissible paths and supplies explicit examples without claiming an existence theorem for every prescribed input.

These models measure capability by the size of a reliably retained vocabulary. They assume the binary wells, coupling and access to the reference. They give no general bound on intelligence, no energy cost per gain and no mechanism selecting electromagnetic interactions or three spatial dimensions. An architecture can add hidden degrees of freedom while leaving the number of independently protected decisions unchanged.

Run `python3 -B -m unittest models.test_lock_budget` for numerical checks, including a shared fast rotation, the exact boundary solution and explicit collisions. The [retention experiments](RETENTION.md) instead disconnect the source and inject a small displacement after each update.
