# What can a reversible pointer record?

Imagine setting a compass needle to north, letting a signal move it, then reading the needle once. The signal is an unknown direction z on the unit circle. Can the final needle position tell us z?

**If the needle moves continuously in the plane at fixed length, some two opposite inputs always leave it pointing the same way.** Let the needle tilt out of the plane and there is a reversible solution. Keep it in the plane and take a second reading at a different time, and there is another.

These are exact statements about specified instruments. We use “write” for a change to the joint state of signal and memory. We use “record” for the observations an outside reader retains. No erasure, permanent storage or thermodynamic cost is assumed.

[What survives disconnection?](RETENTION.md) tests the same spatial pointer under repeated errors and gives an invertible interval memory where one bit survives. [Phase locks](LOCKS.md) test how many bits a fixed feedback budget can protect.

## Why a discrete gate succeeds

The map (z, m) ↦ (z, zm) on two circles copies z when the pointer starts at m = 1. Multiplying the output pointer by the inverse of z undoes it. Both maps are continuous in their inputs.

Now require the pointer to move continuously **from its common starting position**. Its position H(t,z) must depend jointly continuously on time and input. The common start lets us unwrap the whole motion into a real angle. At the end this gives a continuous real function f of the input. The difference f(z) − f(−z) changes sign on a half-turn, so it vanishes somewhere. The final positions there are identical. No decoder, even a discontinuous one, can separate the two inputs.

[CommitCircle](CommitCircle.lean) proves both results. The copying gate exists, but no continuous deformation from the idle gate to that gate can keep the pointer on its circle. The obstruction applies even if the device has internal variables, provided the final record consists solely of this pointer and its path satisfies the stated continuity and starting conditions.

## Two ways to get the missing information

### Tilt the needle

Start a spatial unit vector at the north pole. Rotate it down the meridian labelled by z through an angle θ. Its horizontal component is sin(θ) z and its height is cos(θ). At π/2 the equator encodes z exactly.

[CommitSphere](CommitSphere.lean) defines the rotation for **every** initial pointer, verifies joint continuity and conservation of squared length, and gives its inverse by reversing θ while retaining z. The final image is still a circle. The available path to that circle makes the difference. Intersecting pointer trajectories for different inputs do not make the joint map many-to-one.

### Read the original dial at two times

Keep a circular pointer with initial value m. For z = x + iy use a rotation by the following angle in radians at time t.

    θ(t,z) = t(2−t)x + t(t−1)y/2

At times 0, 1 and 2 the positions are m, m exp(ix) and m exp(iy). Divide the last two by m and take principal arguments. Since x and y lie in [−1,1], neither wraps. Every operation on the signal and pointer is reversible.

| Starting position | Minimum exact readings of the dial | Reason |
|---|---:|---|
| Known | 2 | One final reading confuses antipodes. Read at times 1 and 2. |
| Unrestricted and unknown | 3 | Two readings can agree for antipodes. Include the reading at time 0. |

[CommitHistory](CommitHistory.lean) proves the lower bounds for jointly continuous writes on signal and pointer, beginning at the identity for the known start. For the unknown start each time map is a homeomorphism preserving the signal. Fix any first observed pointer position. Run that time map backwards to find the required initial pointer for each possible signal. From the first observation to the second the pointer again starts from a common position, so the same obstruction applies. This argument allows a second time chosen from the first reading. The displayed schedule attains both bounds.

## How much does a longer window reveal?

The [paired scan](PAIRS.md) leaves a countable product of circles even after the complete original visible history is known. Give a separate reader direct access to the phases of this **fixed initial state**, in order. Record its starting position once, run the two-time rotation for phase zero, then use the last position as the start of the next block. No reset is required.

[ScatterRegister](ScatterRegister.lean) proves that 2N + 1 exact readings of this protocol identify exactly the first N phases. For every finite N the remaining possibilities are homeomorphic to the whole countable product of circles. [ScatterReadLoops](ScatterReadLoops.lean) takes **any sequence of integers**, including an unbounded one, and winds the unread phases by those amounts along a loop of candidate states. Each loop keeps the first N phases fixed. With the base state held fixed, no continuous deformation connects loops with different winding sequences. This remains true even if we discard the entire pointer record and let the first N phases vary during the deformation. This winding indexes hypothetical initial states, with no claim about their speeds in time.

Agreement at every finite horizon identifies the original state. The pointer is reused. The external record grows, and the schedule requires access to each successive phase. This is an additional instrument, with no bound on gain or precision. The result concerns how much of a fixed system is readable as time passes.

## One horizontal reading and one bit

Consider a different instrument. The unknown complex signal has known radius r ≥ 0. The instrument reports its horizontal coordinate with absolute error at most ε ≥ 0, plus the **exact** bit “is the vertical coordinate nonnegative?” Estimates may lie anywhere in the plane.

The least possible worst-case Euclidean error is **√(r min(ε,r))**. At radius one, horizontal uncertainty 0.01 permits a reconstruction error as large as 0.1 even with the correct bit. The error vanishes for an exact coordinate.

* For a reported value t, clip [t−ε,t+ε] to [−r,r]. Join the two extreme points on the indicated semicircle. The disk with that chord as diameter covers every feasible signal. Its centre achieves the bound. [CommitArc](CommitArc.lean) and [CommitBit](CommitBit.lean) prove the geometry.
* Put q = min(ε,r). On the upper semicircle choose the points with horizontal coordinates r and r−2q. They can both report r−q and the same bit. Their distance is 2√(rq), which forces the lower bound for any decoder. [CommitMinimax](CommitMinimax.lean) checks equality, including ε = 0 and ε ≥ r.

The bit is discontinuous at the semicircle boundary. [CommitRegister](CommitRegister.lean) writes it reversibly by toggling a known blank bit when the vertical coordinate is nonnegative. If **every** initial memory value is possible, any reversible update preserving the signal allows every final memory value at that signal. Observing only the horizontal coordinate and final memory then gives worst-case error r even with a perfect horizontal reading. This is a worst-case statement about unrestricted initial conditions. Correlations, partial preparation or earlier memory observations change the problem.

## Scope and reproduction

Reversibility here means an invertible joint update. It permits observations to coincide. Which distinctions survive depends on the memory space, its preparation, the trajectory and what the observer keeps. None of these results establishes that a physical event must be recorded to occur, that gravity performs these writes or that the mechanism dissipates little heat.

Run the [Lean checks](README.md#checks) and `python3 -B -m unittest discover -s models -p test_commit.py` for the independent numerical examples.
