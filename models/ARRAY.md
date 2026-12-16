# One reader, eight bits, two answers

Put two bits at each of four sites on a ring. Read the second bit at ticks 2, 4, …, 16. A stationary sensor can produce only **16 records from 256 starts**. Each record fits 16 starts, even if we keep sampling there every second tick forever. Move the sensor one step forward after the fourth sample. On precisely the same ticks, the 256 starts now give **256 different records**.

The change costs one relocation. We assume the reader can move within the interval without disturbing the array. Both experiments use exact readings and the same reversible dynamics. An exhaustive [test](test_array_memory.py) enumerates all 256 starts. The [proof for arbitrary ring sizes](ArrayRoute.lean) gives the schedule below.

[What if one reading is wrong?](READ_ERRORS.md) The shortest noiseless route cannot guarantee any nonconstant decision across all starts. Extra measurements can protect a snapshot or the entire initial state.

## When a slower clock splits a ring

Each site j has bits (uⱼ, vⱼ). One simultaneous step T replaces them with (vⱼ, uᵢ ⊕ vᵢ), where i is the predecessor of j in the permutation d. The observer reads v. The inverse recovers vⱼ from the first new bit at j and uⱼ by combining that bit with the second new bit at d(j).

For an n-cycle, sample at ticks s, 2s, … with **s a power of two**. Set g = gcd(n,s) and L = n/g.

| Schedule | Bits read | Compatible starts per attainable record |
|---|---:|---:|
| One fixed site, any length t ≥ 2L | t | 2^(2(n−L)) |
| g consecutive sites together for 2L frames | 2n | 1 |
| One site for 2L frames, then the next, through g sites | 2n | 1 |

For example, sampling every other tick on three sites still visits one cycle. Four sites split into two. Sampling every fourth tick on four sites splits them into four.

**Why this works.** Change coordinates at each j to (uⱼ ⊕ v at d(j), vⱼ). This operation is its own inverse and leaves every measured bit unchanged. In these coordinates two steps become one step with wiring d². Iterating this argument gives wiring dˢ for dyadic s. Each visible cycle reveals both recoded bits per site after two samples per site. The rest of the recoded state is arbitrary. Equal-length blocks can begin at different times because the dynamics on each cycle are invertible.

- [ArrayClock](ArrayClock.lean) proves the two-step identity. [ArraySampling](ArraySampling.lean) gives the observable coordinates and an explicit bijection from the remaining choices to the compatible states.
- [ArrayRepair](ArrayRepair.lean) proves the simultaneous schedule is bijective. [ArrayRoute](ArrayRoute.lean) proves the moving schedule is bijective. Fewer than 2n binary readings cannot encode all starts.
- [ArrayResonance](ArrayResonance.lean) shows why the power-of-two condition matters. Start every site at (1,0). The uniform word passes through (0,1) and (1,1) before returning. At every multiple of three, every site reports the same second bit as the all-zero world. A single reading at tick one distinguishes these two. Even a two-site ring, coprime to stride three, has this collision.

The theorem concerns the observation map. The underlying ring never splits physically. A better decoder leaves collisions intact. An altered measurement schedule can remove them.

## What the information geometry measures

Prepare either of two starts on each trial, choosing the second with probability p strictly between zero and one. For the four-site example, use the all-zero start and the start with just u₁ flipped, observing v₀. They have identical fixed-site records. The moving record tells them apart.

For a record y with probability P(y), add up (∂P(y)/∂p)²/P(y) over possible records. This gives the Fisher information in one trial. The fixed-site distribution is constant in p, so its information is **zero**. The moving reader sees the two outcomes with probabilities 1−p and p. It retains **1/[p(1−p)]**, the [full Bernoulli value](https://pure.uva.nl/ws/files/21885430/A_tutorial_on_Fisher_information.pdf#page=4). This measures sensitivity to p, in units that depend on the parameterisation. It is not a count of bits.

[ArrayInformation](ArrayInformation.lean) proves the probability normalisation, differentiates the finite likelihoods and establishes the contrast for every power-of-two stride with g > 1. For any first start, some second start works for all sufficiently long fixed-site records. The result is specific to that preparation pair. A stationary sensor can still carry information about other parameters.

## What survives contact with a writer?

[ArrayTrace](ArrayTrace.lean) and [ArrayWindow](ArrayWindow.lean) allow a finite alphabet, w cells per site, a shift within each site and any reversible update whose outgoing symbol depends only on that site. On one n-cycle, wn consecutive readings recover the state. Replacing the incoming symbol at the same port on every tick can drive **any** start to **any** target in wn ticks. At that length the final state depends only on the written word. Both thresholds are sharp for a nontrivial alphabet.

[ArraySector](ArraySector.lean) handles several cycles. [ArrayMark](ArrayMark.lean) allows an arbitrary overwrite of one specified incoming cell after each tick. Two starting states remain distinguishable at all times under all such errors exactly when they differ outside that port's cycle. This worst-case model differs from a single reset, weak random errors and passive observation.

## Open the ring into an infinite line

Give the sites integer indices. Keep the XOR rule with i = j−1. Observe v at site zero at **every integer time**, including the entire past. Every such binary trace is possible. For each one, the compatible initial states form a Cantor space with one free bit per upstream site, even for a permanently silent reader. This is a statement about the product topology. Cantor space has topological dimension zero despite the infinitely many binary choices.

Write w(j,t) for v. The recurrence is w(j+1,t+2) = w(j,t) ⊕ w(j,t+1). Given a site's trace, reconstructing the preceding trace takes one free starting bit. [ArrayIntegral](ArrayIntegral.lean) constructs all solutions in both time directions. [ArrayLine](ArrayLine.lean) identifies these solutions with actual initial states. [ArrayFibre](ArrayFibre.lean) proves the homeomorphism.

After the change of coordinates Y(j,t) = w(j,t+2j), this is the classical three-dot system of Ledrappier. See [Franks and Kra, p. 14](https://sites.math.northwestern.edu/brk762/papers/polygonal.pdf#page=14) and [de la Rue, p. 3](https://delarue.perso.math.cnrs.fr/Publis/Mix23/mix23.pdf#page=3). The classical system and its dyadic parity relation are prior work.

For k = 1, 2, 4, …, the two middle terms cancel on doubling, giving

    w(j+k,t+2k) = w(j,t) XOR w(j,t+k).

[ArrayDyadic](ArrayDyadic.lean) and [ArrayReturn](ArrayReturn.lean) give a silent example. Set the first hidden bit to one. At time k every site j ≥ −k has returned to its initial state, while the second bit at −k−1 has changed. The states at these times are all different and converge to the initial state in the product topology. Every bounded spatial window has an exact period. There is no common finite period for the full trajectory.

## Reproduce the finite comparison

Run from the repository root.

```sh
echo '{"n":4,"site":0,"quiet":0,"stride":2}' | python3 -B models/array_memory.py
python3 -B -m unittest models.test_array_memory
```

The [checker](array_memory.py) works over the binary field. The layout of an initial state is all u bits followed by all v bits. Each extra unit of rank halves the number of compatible starts. The first command returns fixed rank 4, mobile and panel rank 8, and an explicit nonzero start indistinguishable from zero at the fixed sensor. Strides 1 through 64 can be tested. The proof covers dyadic strides only.

The other fields describe separate experiments on the same wiring. A burst a starts the array with uⱼ = 0 and vⱼ = a at the preceding site. After `quiet` ticks both cells of `site` are erased once. The silent basis describes burst differences hidden by the remaining cells. On two sites the erased site's own input survives at time zero while the whole burst remains ambiguous. One quiet tick preserves the whole burst and four can hide the site's own input. The flip ranks concern repeated disturbances, one opportunity per tick, independent of the sampling schedule.

These calculations use stipulated bits, wiring, clocks and exact measurement. A physical application needs evidence for those assumptions and for the cost and back-action of moving a reader.
