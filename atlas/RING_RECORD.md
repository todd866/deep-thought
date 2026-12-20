# A ring reaches the pairwise stability limit

The [interaction energy bound](INTERACTION_ENERGY.md) allows n signs and their pairwise products. At unit mean squared norm the largest possible squared open decoding radius is 2/(n+1). Recording all n(n+1)/2 distinct singles and pairs attains it. For n ≥ 2, a ring with only n+1 sign readings does too.

Place a fixed +1 reference next to the n signs and join them in a cycle. Record the product at each neighbouring pair, including the closing edge. For three signs a,b,c the four readings are a, ab, bc, c. The reference fixes the overall sign. Without it the products would be unchanged under simultaneous reversal.

## Why the cycle works

Multiplying the edge readings gives +1 because every vertex appears twice. Starting at the reference and multiplying successive readings recovers each input sign. Any one missing reading equals the product of all the others. Consequently distinct records differ on at least two edges. Reversing a contiguous block of input signs changes only its two boundary edges, so two is exact.

Each unscaled record has squared norm n+1. A differing edge contributes four to squared distance. After division by √(n+1), the minimum squared distance is 8/(n+1). The largest open decoding radius is half the minimum distance, attaining the upper bound. This is the familiar single parity check represented by a cycle. The comparison uses the degree-two bound and the same quadratic budget for both designs.

## What extra comparisons buy

| Eight input signs | Ring | All pairs including reference |
|---|---:|---:|
| Scalar sign readings | 9 | 36 |
| Minimum number of changed readings | 2 | 8 |
| Open Euclidean radius at unit norm | √(2/9) | √(2/9) |
| Arbitrary known erasures tolerated | 1 | 7 |

With two missing ring edges, the component disconnected from the reference can reverse all its signs. Exactly two inputs are compatible with the remaining readings. For the dense design, a reversal of h signs changes h(n+1−h) edges, at least n. Fewer than n known erasures cannot hide all these differences. An unknown flip is different from a known erasure. The ring detects a single flip but cannot generally locate it.

The ring is minimal for **binary readings with single-erasure recovery**. Deleting one leaves at least n bits to distinguish 2ⁿ inputs. This does not prove minimality among arbitrary real-valued embeddings. Equal quadratic norm says nothing about the energy of computing, routing or maintaining the readings.

[Lean](RingRecord.lean) verifies the adjacent-product representation, the product constraint, energy, distance, recovery after one erasure, exactly two completions after two erasures and the binary count bound. The Euclidean normalisation above relates those results to the previous bound. [Tests](test_ring_record.py) enumerate all words through eight signs, all one- and two-edge omissions and the dense control. Run sh atlas/check-ring-record.sh and python3 -B -m unittest atlas.test_ring_record.
