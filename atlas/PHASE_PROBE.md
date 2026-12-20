# An arbitrary hidden sequence behind the same complete motion

For the [reversible planar driver](PHASE_DRIVER.md), choose any two-sided
binary word. There is a distinct initial state for each word. Three updates
advance the word by one bit. Yet all these states generate the same
labelled point trajectories at every real time. Each produces the visible
sign sequence + − − repeated forever. Even observing the entire point
cloud, including all its topological changes, cannot distinguish them.

One fixed intervention on the driver separates the states. At the start
of block n, subtract 1.05 from the previous-value coordinate, leave the
current coordinate unchanged and take one update. The resulting sign is
positive exactly when hidden bit n is true. Any actual subtraction in
[1.048, 1.052] works. Equivalently, at the midpoint of the resulting pulse,
the [topological hole](PHASE_WORD_FLOW.md) at radius 3/4 exists exactly
when the hidden bit is false.

The intervention is invertible. Undo the update, add back the actual
subtraction and advance three ordinary steps to reach the next block.
This assumes exact state operations, including knowledge of the applied
subtraction. Reading the driver directly or manipulating it provides
access beyond passive observation of its point-cloud output.

## Construction

Write aₙ for the positive value at time 3n. The following two values are

    bₙ = (68aₙ + 16aₙ₊₁ − 315)/273
    cₙ = (16aₙ + 68aₙ₊₁ − 315)/273.

Choose aₙ using the hidden bit and the sum S = aₙ₋₁ + aₙ₊₁.

| Bit | Equation for aₙ | Verified interval |
| --- | --- | --- |
| True | (1575 + 64S)/4097 | [0.39, 0.41] |
| False | (630 − 16S)/2047 | [0.29, 0.31] |

The two intervals place the positive value on opposite sides of the
driver's clipping threshold of 1/3. Both negative values are below −1.
This is why the previous uniqueness result for fully saturated orbits
can coexist with this ambiguity in sign-only observations.

[PhaseBranch.lean](PhaseBranch.lean) builds the solution by iterating
the equations on the whole two-sided sequence with a uniform contraction
bound of 1/16. [PhaseSilent.lean](PhaseSilent.lean) checks every update,
including negative times. [PhaseProbe.lean](PhaseProbe.lean) proves
uniqueness in the specified intervals, the shift identity, injection of
words into initial states, identical passive motion, probe tolerance,
topological decoding and exact restoration.

The hidden information resides in real-valued initial conditions of
unbounded precision. No energy cost or physical reversibility of a
measurement apparatus follows from invertibility of the state map.

Run `sh atlas/check-phase-branch.sh`, `sh atlas/check-phase-silent.sh`,
`sh atlas/check-phase-probe.sh` and `sh atlas/check-tests.sh` from the root.
The independent test solves all 3N original periodic equations over
rational numbers for every binary word of length N = 1 through 5.

## Hidden dynamics at every resolution

[PhaseCantor.lean](PhaseCantor.lean) shows that the seed map is a
topological embedding of the two-sided binary shift into the plane.
The image is compact. Together with `hiddenShift`, this gives a conjugacy
between the full shift and the third iterate of the driver on that image.
A single driver step need not preserve this section.

Take any encoded state and any nonnegative integers k and m. Replace
bits k through k+m−1 freely, keeping all other bits fixed.

* All 2^m seeds are within 16^(−k) of the original in the maximum norm.
* Every pair of distinct choices separates by at least 0.08 in the
  driver at some step 3(k+j), with 0 ≤ j < m.
* Their complete visible point trajectories agree throughout.

For example, k = 10 and m = 20 give over a million states within
10^(−12) of any encoded state. Each pair separates by step 87.
Different pairs may separate at different steps. The proof bounds the
initial distance from above and makes no claim that a finite-precision
device can prepare arbitrary words.

The binary sequence space is a Cantor space. Infinitely many choices
coexist here with zero topological dimension. This distinguishes hidden
dynamical complexity from the dimension of the ambient state space.

Run `sh atlas/check-phase-cantor.sh` to check the quantitative bounds,
embedding and compactness in Lean.
