# How much topology can a single record hide?

Two instruments start at 7 and −3. Record the sign of each at every tick. Here is the entire future, including tick zero.

| Tick | First | Second |
|---|---|---|
| 0 | + | − |
| 1 | + | − |
| 2 and every later tick | + | + |

**The set of initial states consistent with this one record contains a homeomorphic copy of every separable metric space.** That includes circles, surfaces of any genus, tori of arbitrarily high dimension and the Hilbert cube itself. The copies of compact metric spaces are closed. All examples use one reversible update, one initial squared amplitude and the same exact past readings of both instruments.

The signs are robust. The first reading stays at least 1 and the second stays at least 1/5 from zero. An error smaller than 1/5 in each future reading cannot change the table. Yet keeping the actual values of the second instrument reveals one new real parameter per tick. Every parameter influences an observable.

[ScatterUniversal.universal and closed_copy](ScatterUniversal.lean) state the embedding results. A homeomorphic copy preserves the topology of the chosen space within the set of compatible states. The theorem leaves the topology of that entire set open. It also leaves open which subsets arise naturally, survive perturbations of the dynamics, or carry substantial probability.

## A reversible update

A finite group holds a vector of real readings. A line of incoming cells and a line of outgoing cells each hold one vector at every distance from the group. Each tick the nearest input interacts with the group and leaves on the output line. All the other cells shift one place. There is no reset.

Keep each vector's mean. For a coordinate with deviation x from the group mean and deviation u from the incoming mean, the new deviations are

    group      x′ = (3x + 4u)/5
    outgoing   w  = (4x − 3u)/5.

Apply the same reflection to x′ and w to recover x and u. The [reflection](ScatterGate.lean) and [shift](ScatterLine.lean) preserve the sum of squares and every squared distance between finite-energy states. Distinct full states cannot merge at the same tick. This use of “energy” specifies a quadratic norm. The model has no temperature, work reservoir, physical memory device or gravitational field equation.

The familiar idea of obtaining a contraction as the visible part of a larger reversible system appears in [Eisner, Farkas, Haase and Nagel, §D.8](https://www.math.uni-leipzig.de/~eisner/book-EFHN.pdf#page=521). Here we specify the incoming data, the observations and their inverse problem.

## Where the dimensions enter

Give input cell n a dial tₙ between zero and one. In the order of the two instruments, its vector is

    2⁻ⁿ (tₙ/2, √(4 − tₙ²)/2).

The squared amplitude is 4⁻ⁿ at every setting. Initially the output line is empty. The total is 7² + (−3)² + 4/3 = 178/3. Running time backwards exposes only the initial output line to the group, so all dial choices have the same analogue past.

Write yₙ for the second reading. Its mean reference is 2. The recurrence gives

    yₙ₊₁ − 2 = (3/5)(yₙ − 2) + (4/5) 2⁻ⁿ g(tₙ),
    g(t) = (√(4 − t²) − t)/4.

The [function g](ScatterArc.lean) is strictly decreasing, positive and at most 1/2. This bounds y₁ above by −3/5. From tick 2 onward yₙ ≥ 2 − 5(3/5)ⁿ ≥ 1/5. The first reading is 4 − yₙ and yₙ ≤ 3. Two consecutive exact second readings determine g(tₙ) and hence tₙ. A reading at fixed precision eventually loses sensitivity to individual later dials.

[ScatterCube](ScatterCube.lean) proves that the map from dial sequences to initial states and the map to analogue histories are both embeddings with closed images in the product topology. The dial space is the Hilbert cube, a countable product of unit intervals. Composing with [Mathlib's embedding of separable metric spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/PiNat.lean#L1160) gives the universal result. [prefix_iff](ScatterUniversal.lean) identifies precisely which dials an exact finite record determines.

## What even the exact values miss

Recovering the dials identifies a member **within the chosen family**. Now allow every finite-energy initial state of the same system. Fix the total at 178/3, the initial incoming cell budgets at 4⁻ⁿ and the full forward analogue readings of both instruments to those of any one dial sequence.

**The entire set of compatible states is homeomorphic to Cantor space**, the space of infinite binary sequences with the product topology. Adding the exact past leaves the answer unchanged. [ScatterExact.full and cantor](ScatterExact.lean) prove both the exhaustive description and the topology.

Why one bit per cell? Two consecutive readings determine the deviations of the incoming cell from its own mean. Squared amplitude then determines the magnitude of that mean. For a cell (a,b), replacing it by (−b,−a) changes only the sign of the mean. At the zero dial setting, the first cell could be (0,1) or (−1,0). They produce the same change in the instruments. Each cell can make this choice independently. The total budget leaves nothing for the initial outgoing line.

[ScatterFibre](ScatterFibre.lean) proves necessity and [ScatterBlind](ScatterBlind.lean) constructs every alternative. The means in this family are all nonzero. Measuring their signs in addition would remove the ambiguity. The initial per-cell budgets matter. Without them the centred readings leave the magnitudes of the individual means undetermined.

[Dropping the cell budgets](INVERSE.md) changes the topology even when every group reading and the total stay exact. The follow-up proves the minimum compatible total, the connected component count for a finite list of cell measurements and a sharp error threshold for changing hidden signs.

## Which histories are possible?

[ScatterHistory.realizable](ScatterHistory.lean) gives an exact characterization. An entire forward history of group readings is possible at finite energy if and only if its mean stays fixed and the squared deviations of every member have finite sum over time. The centred input is forced by two successive deviations, uₙ = (5xₙ₊₁ − 3xₙ)/4. [ScatterPower](ScatterPower.lean) proves the sum bound with its exact remainder.

For a group of two with zero mean, give one member a desired infinite sign sequence and prescribe nonnegative margins rₙ. [ScatterSymbols.margin_iff](ScatterSymbols.lean) proves that the signed inequalities are feasible exactly when the sum of rₙ² is finite. Positive margins encode strict signs. No fixed positive margin can last forever in this zero-mean experiment.

[ScatterPast](ScatterPast.lean) makes this concrete. Both instruments read zero throughout the entire past. At tick n+1 the second one reads ±2⁻ⁿ with any prescribed sequence of signs. All choices have the same cell-by-cell squared amplitudes and total 34/3. The initial line contains the word. Reading it requires increasing precision. The first experiment instead hides continuous variation behind signs that stay well separated from zero.

## Agreement, reversibility and a control

For any finite-energy initial state, [every fixed coordinate converges](ScatterConsensus.lean) to the initial group mean in the group and to zero on both lines. This is convergence in the product topology. Distances measured by the full sum of squares stay fixed. Differences move beyond every fixed window.

The same local limit holds [in both time directions](ScatterArrow.lean). Any real reading that is continuous at the equilibria in this topology and nondecreasing on every finite-energy trajectory must depend only on the conserved mean there. This rules out a strictly increasing clock of that kind. It does not rule out a clock with a restricted set of starting states.

For initial votes ±1, the [strict majority](ScatterCode.lean) eventually becomes unanimous. A tie precludes even one tick of strict unanimity. The [vote bounds](ScatterVotes.lean) quantify the effect of changed initial votes. The rule uses a specified alphabet and a conserved statistic. It cannot explain the emergence of that alphabet.

Two controls limit what a long record can certify.

* **A delayed disturbance.** Start at (1,1) and place a single (2,−2) pulse L cells away. The readings stay at (1,1) through tick L. One turns negative at L+1. Permanent positive agreement resumes at L+2. [The total stays 10](ScatterDelay.lean) for every L, so a budget alone gives no uniform settling time.
* **A finite return path.** Reconnect the output to the input through L quiet cells. Starting from (1,1,−1), for every L ≥ 3 all signs are positive from tick 3 through L. At L+1 the negative sign returns. [ScatterEcho](ScatterEcho.lean) computes the first echo exactly. [ScatterRing](ScatterRing.lean) proves recurrence using [compactness and distance preservation](ScatterReturn.lean). Here every convergent continuous reading of the group is constant along the orbit. The return path changes the long-run inference.

## Reproduce

Run `python3 -B models/scatter_check.py` for exact rational comparisons through the first return and rewind. Run `python3 -B -m unittest discover -s models -p 'test_scatter*.py'` for the controls. The [model checks](README.md#checks) build the Lean proofs and audit their axioms.

The [nonlinear phase gate](SQUARE_BATH.md) uses the same queue geometry to realize any continuous visible response bounded by half the input norm. It gives a two-sided bound on integrated visible amplitude and a finite-ring echo.
