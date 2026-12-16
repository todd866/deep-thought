# Which hidden states fit a perfect record?

Start with the two instruments in [the reversible line](SCATTER.md). This time keep both real readings at every integer tick, in the past and future. Also fix their total squared amplitude, including both hidden lines, at 178/3.

**The topology of the remaining possibilities depends on which additional measurements we have.** For any of the exact histories in the [dial experiment](ScatterCube.lean), we can compare the following observations while holding the history and total fixed.

| Additional measurements at tick zero | What remains possible |
|---|---|
| None | One connected, noncompact space. It can be continuously shrunk to a point. |
| Squared amplitudes of the first N incoming cells, each at its dial value | Exactly 2ᴺ connected pieces. Each piece can be continuously shrunk to a point. |
| Squared amplitudes of all incoming cells, each at its dial value | Cantor space, with one independent choice of sign per cell. |

Each new measurement **removes** states. It can split one connected piece into two by removing the continuous paths between them. The experiment changes the information available to the observer. It never adds a degree of freedom to the dynamics.

The first row also contains an embedded copy of every separable metric space, including tori of arbitrarily high dimension. A loop that cannot contract within a chosen torus can contract when it is allowed to leave the torus. Finding a complex subspace alone cannot establish an obstruction for the whole system.

A [paired sensor](PAIRS.md) closes that loophole. One scan fixes the sum of the incoming and outgoing squared amplitudes at each index. For the same reference history, the entire compatible set is then a countable product of circles.

## Try a short record

The [finite checker](record_audit.py) needs only Python 3.10 or later. Give it vectors in time order. Quote rational values to keep the arithmetic exact.

```sh
echo '{"rows":[[7,-3],["23/5","-3/5"]],"budget":"178/3"}' | python3 -B models/record_audit.py
```

The two observed rows require at least 117/2. The reported next centre is (89/25, 11/25). The second reading y can take exactly the values satisfying

    (y − 11/25)² ≤ 4/15.

The first sign must be positive. The second can be either sign or zero. Try adding one more row to the array.

| Candidate next row | Minimum total | At 178/3 |
|---|---:|---|
| (89/25, 11/25) | 117/2 | Possible |
| (101/25, −1/25) | 2961/50 | Possible |
| (21/5, −1/5) | 2989/50 | Impossible |

This illustrates the danger of dropping a hypothesis from the earlier sign prediction. [ScatterExample](ScatterExample.lean) proves the interval and all three alternatives for the second coordinate. It also proves that knowing the incoming cell at index 1 has squared amplitude at most 1/4 forces y > 3/20. The group mean fixes the other coordinate. The Python checker accepts a total budget only. The extra cell constraint is a separate Lean result.

The command reads JSON from standard input or a filename. It exits with 0 for possible, 1 for an incompatible record and 2 for invalid input. It returns each prefix minimum up to the first mean conflict. The zero-based `first_failure` is the earliest mean conflict or budget overrun. A later mean conflict makes a full-record minimum impossible even if the budget was exceeded earlier. Omit the budget to compute the minimum alone.

## An exact forecast from a finite history

Write vₖ for the group vector at tick k, d for its number of entries and xₖ for its deviations from the common mean m. For any candidate sequence v₀ through vₙ, a change of mean is impossible. Otherwise the unique centred incoming cell at tick k is

    uₖ = (5xₖ₊₁ − 3xₖ)/4.

[ScatterWindow](ScatterWindow.lean) shows that the least initial squared amplitude is

    Pₙ = ‖v₀‖² + ∑_{0 ≤ k < n} ‖uₖ‖².

Any exact total E ≥ Pₙ works. [ScatterReach](ScatterReach.lean) stores the surplus in a common offset of one outgoing cell. The next observation has mean m and lies within squared radius R² = (16/25)(E − Pₙ) of m + (3/5)xₙ. Every point of this ball in the mean hyperplane is attainable.

For one coordinate the squared radius is R²(d−1)/d. Moving that coordinate costs extra because the other d−1 entries must compensate. Equal sharing minimises that cost. For d = 1 the sole reading is fixed. [ScatterForecast](ScatterForecast.lean) and [ScatterRadius](ScatterRadius.lean) prove both necessity and sufficiency. In the checker, `+` and `-` indicate guaranteed strict signs, `0` is forced zero and `?` covers every other case, including a zero endpoint. The implementation is tested against the forward update and the Lean example. Lean checks the mathematical bounds. It does not verify the Python parser.

## The price of an entire history

For a complete record indexed by the integers, two conditions are necessary before assigning a finite minimum. The mean is constant, and the sum of squared deviations over all ticks is finite. Under exactly those conditions [ScatterInverse.possible](ScatterInverse.lean) gives the criterion E ≥ P, where

    P = d m² + (1/4) ∑ₖ ‖xₖ‖² + (15/16) ∑ₖ ‖xₖ₊₁ − xₖ‖².

The second sum charges for change. An alternating sequence can require much more squared amplitude than a steady one of the same length and magnitude. [ScatterEnvelope](ScatterEnvelope.lean) derives this identity by summing the forced inputs in both time directions, counting the initial group once.

For these results, energy means the sum of squared coordinates in a specified reversible model. No conversion to joules, dissipated heat, information-processing cost or gravitational mass is assumed.

## The entire set of possibilities

The record fixes the initial group and every centred cell on both lines. Let a and b be the sequences of incoming and outgoing cell means. [ScatterSplit](ScatterSplit.lean) proves that all remaining choices satisfy just

    ∑ₙ (aₙ² + bₙ²) = (E − P)/d.

[ScatterLevel.classify](ScatterLevel.lean) gives a homeomorphism in the product topology. It includes all the compatible states. Below P the set is empty. At P both sequences are zero and the state is unique. At any higher E the set is a sphere of square-summable sequences with the indicated total. These statements apply to any valid history of a finite, nonempty group.

* **Contraction.** [Slide](ScatterSlide.lean) moves the first sequence one place to the right, starting arbitrarily far out. Each coordinate moves continuously. [Contract](ScatterContract.lean) then puts the mass into the free slot while scaling down everything else. All stages stay on the sphere. This is a deformation of candidate initial states. The actual reversible update preserves their distances.
* **Subspaces.** [Shell](ScatterShell.lean) splits a prescribed amount between each pair of coordinates along a circular arc. Independent dial positions give a closed embedded Hilbert cube for any positive surplus. The usual embedding theorem then covers every separable metric space.
* **Closure.** In the product topology, knowing only an **upper bound** on energy gives a compact set. With the distance from the full sum of squares, mass moving out to infinity need never approach a limit. The compact set is exactly the product-topology closure of the set with that **exact total**. In [ScatterEscape](ScatterEscape.lean) any deficit can be placed just beyond a growing observed prefix. Every fixed coordinate converges while the total fails to converge to the total of the limit.

These phenomena have classical precedents. [Azagra and Dobrowolski](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EF2567AC8BB3AB616906BCA0CC2DD7D0/S0008439500015496a.pdf/div-class-title-real-analytic-negligibility-of-points-and-subspaces-in-banach-spaces-with-applications-div.pdf#page=1) discuss Bessaga’s result on the Hilbert sphere. [Halmos](https://csclub.uwaterloo.ca/~pbarfuss/Paul%20R.%20Halmos%20-%20A%20Hilbert%20Space%20Problem%20Book%20%281982%29%20%5B978-1-4684-9330-6%5D.pdf#page=196) discusses weak limits on that sphere. The proofs here work directly with the coordinates, the observation map and its inverse.

## Exact and approximate cell measurements

For the dial history, incoming cell n has positive mean μₙ and squared amplitude 4⁻ⁿ. Observing this amplitude determines the magnitude of the mean, leaving two possible signs. [ScatterJoint](ScatterJoint.lean) connects this fact to the previous Cantor result. For the first N cells [ScatterCalibration](ScatterCalibration.lean) exhibits the product of N binary choices with a remaining sphere of strictly positive squared radius. The [splice](ScatterSplice.lean), [product decomposition](ScatterPrefix.lean) and [component count](ScatterComponents.lean) include N = 0. The intersection over all N is the previously classified Cantor space.

Now give the reading of squared amplitude in cell n an absolute error allowance εₙ ≥ 0, keeping the total and the complete group history exact. Choose two states from the original Cantor space. [ScatterTolerance.joined_iff](ScatterTolerance.lean) proves that a continuous path between them through the enlarged set exists exactly when every changed sign satisfies

    εₙ ≥ 2 μₙ².

A continuous sign reversal must cross zero. The same mean contributes μₙ² to each of two coordinates, so at that point the cell has lost 2 μₙ² of its squared amplitude. Conversely [ScatterRotation](ScatterRotation.lean) temporarily moves that amount to the outgoing mean, preserving the total. All sign reversals can happen at once. This classifies paths between the original exact alternatives, without counting every component of the enlarged set.

The threshold lies between half and all of 4⁻ⁿ. Any fixed positive **absolute** allowance eventually permits every sufficiently distant reversal. A **relative** allowance strictly below half protects every original distinction. At exactly half, the all-zero dial settings permit every reversal. An infinite supply of distinctions here depends on the measurement rule.

## Reproduction

Run `python3 -B -m unittest discover -s models` and the [Lean model checks](README.md#checks). The tests include exact forward simulations, all 243 five-tick ternary profiles for a centred pair, CLI failures and sign thresholds separated by 10⁻⁵⁰.
