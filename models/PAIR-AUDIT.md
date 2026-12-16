# When every proper subset of a scan is possible

Fix the [paired experiment](PAIRS.md) with all dials at zero. Keep the entire visible history, the total squared amplitude and the first paired scan exact. For the scan one tick later, give the **differences from the reference second scan**. Number the pairs from zero at the junction. A missing measurement imposes no constraint.

Try three measurements. Pairs 0 and 1 match the reference. Pair 3 is higher by 1/32.

```sh
echo '[0,0,null,"1/32"]' | python3 -B models/pair_audit.py
```

No state fits. Pair 0 forces the first two outgoing loads to be zero. Pair 1 then forces the load at index 2 to vanish. Pair 3 requires it to exceed the nonnegative load at index 4 by 1/32. Drop **any** of the three measurements and a compatible state exists.

Now give each reading an absolute error allowance of 1/96.

```sh
echo '[0,0,null,"1/32"]' | python3 -B models/pair_audit.py --error 1/96
```

The checker returns outgoing loads (1/96, 0, 1/48, 0, 0). The predicted differences at pairs 0, 1 and 3 are −1/96, −1/96 and 1/48. Every residual fits exactly. Any smaller allowance fails.

## The obstruction can be arbitrarily long

For k ≥ 0, ask for zero difference at the junction and at pairs 1, 3, …, 2k−1. At pair 2k+1 ask for a positive difference

    A = (1/2) 4⁻²ᵏ.

Those k+2 comparisons cannot hold together. The junction and the equalities force the outgoing loads at 0, 2, …, 2k to vanish. The final comparison needs a positive load at 2k.

Remove a comparison. Starting just beyond the missing link, set the remaining even loads through 2k to A. Set the other loads to zero. If the missing comparison was the junction, start at 0. If it was the last one, use all zeros. The [load bounds and lifting theorem](ScatterLoads.lean) ensure that each solution has a complete reversible state behind it. [ScatterObstruction](ScatterObstruction.lean) proves impossibility and every single deletion for arbitrary k and every dial setting. The executable checker specialises to the zero dial.

For a uniform absolute error ε on these comparisons, the first load is at most ε and each link adds at most ε. The last comparison can fit only if A ≤ (k+2)ε. At equality take the even loads o₂ᵢ = (i+1)ε for 0 ≤ i ≤ k and all others zero. Each load respects its cap and every requested difference is within ε. Thus the threshold is exactly A/(k+2). [ScatterThreshold.possible](ScatterThreshold.lean) proves this for all k, every dial history and every real error allowance. The reference history and first scan stay exact throughout.

## What the checker verifies

The input is a nonempty JSON array of integers, rational strings and `null` entries. The optional error allowance is nonnegative. Each outgoing load oᵢ is between 0 and 4⁻ⁱ/2 in this experiment. The allowed values include both endpoints. For a finite prefix, all unmentioned loads can be zero.

The [algorithm](pair_audit.py) visits the even cells in descending order, crosses from 0 to 1 and follows the odd cells in ascending order. Each measured difference joins neighbouring cells along that path. An omitted reading breaks the path. After subtracting the measured offsets and changing sign across the junction, neighbouring unknowns differ by at most ε. Expand the current feasible interval by ε on both sides, then intersect with the next cell's interval. A backward pass recovers a witness.

On failure the checker reports an inclusion-minimal set of pair indices in path order, the two endpoint cells and their remaining gap after allowing the accumulated error. All earlier intervals had a feasible assignment. Walking back to the nearest endpoint incompatible with the new one gives a conflict which disappears on any cut. The returned `core_error_threshold` is the least common allowance that resolves this particular conflict. The endpoint gap closes by one allowance per edge. Every shorter segment was already feasible, so the endpoints give the last remaining condition. A different part of the scan could contain another conflict.

Exit codes are 0 for possible, 1 for impossible and 2 for invalid input. [The tests](test_pair_audit.py) compare against enumerated small systems, check the reported witnesses, replay every deletion and test rational tolerances just below the threshold. The Lean theorems cover the model equations and the family of exact contradictions. The Python implementation has its own tests.

```sh
python3 -B -m unittest discover -s models -p test_pair_audit.py
```
