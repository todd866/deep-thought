# How many times can the hidden state wind?

Fix the reversible update, the two real instrument readings at every past and future integer tick, and the total squared amplitude 178/3. Use any one of the histories in the [dial experiment](ScatterCube.lean). An extra sensor pairs each incoming cell with the outgoing cell the same distance from the junction. It reports the sum of their squared amplitudes. A scan reads every pair.

| Extra data from the reference state | Topology of the compatible initial states |
|---|---|
| No scan | The whole space [contracts to a point](ScatterJoint.lean). |
| One exact scan at tick zero | The whole space is a [countable product of circles](ScatterTorus.lean). |
| Exact scans at ticks zero and one | The whole space is [Cantor space](ScatterRepeat.lean). |
| First scan exact, second with any fixed absolute allowance δ > 0 per pair | A countable product of circles [survives as a retract](ScatterResolution.lean). |

A retract comes with a continuous way back from the larger space that fixes every point of the embedded copy. If a loop could unwind in the larger space, projecting the deformation back would unwind it in the copy. That rules out the escape route available when we merely [embed a torus in a contractible space](INVERSE.md).

## Where the circles come from

The time series fixes the centred part of every cell on both lines. Write aₙ and bₙ for the incoming and outgoing means. In the reference state these means are μₙ > 0 and zero. The first scan reads 4⁻ⁿ at pair n. [Subtracting the reference reading](ScatterPairs.lean) gives

    2 (aₙ² + bₙ² − μₙ²).

So every exact match has (aₙ, bₙ) on a circle of radius μₙ. Conversely, **every** choice of these angles gives a state with the prescribed total and the same complete history. The continuous construction, the proof that it exhausts the alternatives and the inverse are in [ScatterTorus](ScatterTorus.lean). All state spaces use the product topology.

Choose an integer kₙ for each pair. Turn its angle kₙ times while a common parameter runs from zero to one. This gives one closed path, even for an unbounded sequence of integers. Any difference in the sequences prevents the two paths from being continuously deformed into each other while fixing the base point. The proof [projects each loop onto one circle](ScatterLoops.lean) and checks its [winding number](ScatterWinding.lean) with [mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/FundamentalGroupCircle.lean).

With only one scan, a pair still protects its winding when its allowed absolute error is less than 2μₙ². Then the pair of means cannot simultaneously vanish, so [normalising it](ScatterPhase.lean) is continuous. This argument works even when all other pairs go unmeasured. Relative error strictly below half of 4⁻ⁿ at every pair protects every winding. This is a sufficient condition.

## Why the second scan matters

Now advance the reversible system one tick. Keep the first scan exact. Let oₙ be the squared amplitude in outgoing cell n at tick zero. These numbers are nonnegative. The [second reading minus its reference value](ScatterRepeat.lean) is

    Δ₀ = −(o₀ + o₁)
    Δₙ₊₁ = oₙ − oₙ₊₂.

The junction equation follows from conservation and the known instrument readings. The other equations follow from the two opposite shifts. Exact agreement at the junction forces o₀ and o₁ to vanish. Each further comparison forces one more zero. In fact, repeating just the first m pairs for m ≥ 1 gives agreement exactly when the first m+1 outgoing loads vanish.

With every outgoing load zero, only the two horizontal endpoints of each circle remain. These are the independent signs of the [incoming-only calibration](ScatterJoint.lean). The conclusion uses the reference state with an initially empty outgoing line.

For any fixed δ > 0, choose N ≥ 2 with 4⁻ᴺ ≤ δ. Keep the first N pairs at their reference angles and turn all the others freely. Every outgoing load is now between zero and δ. Each difference above stays within δ and the junction difference is zero. The first scan still fixes every radius. Reading back the angles from index N onward gives the retraction. [ScatterLoops.second_scan](ScatterLoops.lean) proves distinct loop classes for every sequence of integer windings in this enlarged set. This does not classify all of its components.

The loops here vary **candidate initial states**. The time evolution advances the line by one tick. Winding in the first sense establishes no angular speed in the second. The exact first scan is an infinite list of extra observations. The experiment makes no inference about heat, gravity or the emergence of a physical recording mechanism.

## What if the first scan also has errors?

[With positive absolute allowances on both scans](PRECISION.md) the same sufficiently distant torus can contract. At nearer indices, particular loops appear and disappear at explicitly computable thresholds.

## Can the observations contradict one another?

[Try the second-scan checker](PAIR-AUDIT.md). Three readings can be impossible together even though each pair of readings fits. The same obstruction occurs for arbitrarily long lists in which dropping any one reading restores compatibility.

## Reproduce

Run the [Lean model checks](README.md#checks) and `python3 -B -m unittest discover -s models -p test_scatter_pairs.py`. The [rational tests](test_scatter_pairs.py) use finite prefixes and the forward and reverse update. The proofs cover the infinite line.
