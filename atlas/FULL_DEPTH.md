# Move first, then measure

A complete tree has D phase levels. An observer starts at the root
with two known candidate states. Each action either advances one level
or buys a fresh sign reading. At level m the maximum bias is
(2^m−1)/2^D. A reading of bias s agrees with the true sign with
probability (1+s)/2. The [geometry](DEPTH_FRONTIER.md) supplies this
ceiling and a leftmost path attaining it.

For any positive budget B, the observer can spend the first
min(B−1,D−1) actions advancing, then use every remaining action to read
at maximum bias. **A randomised decoder of those readings can match
both conditional output probabilities of any adaptive binary decision.**
This preserves expected loss under every prior on the two states.

The [earlier proof](JOINT_COST.md) covers B ≤ D. For B ≥ D,
[FullDepth.equivalence](FullDepth.lean) identifies exactly the same set
of binary decision probabilities for adaptive policies and decoders of
B−D+1 independent signs at the deepest level. Policies can stop early,
choose weaker biases and branch on every result. Legal moves stay
within the tree. The budget caps each branch separately.

## The argument beyond the last level

When only enough actions remain to reach the bottom and read once,
the likelihood bound from the earlier proof gives a single-sign decoder.
With spare actions an early read of bias s can instead be simulated
from a deep read of bias S by flipping its sign with probability
(1−s/S)/2. Induction simulates each continuation from the remaining
deep signs. The converse uses the actual descent followed by the chosen
decoder. This matches the decision probabilities without reconstructing
the original sequence of actions.

## Example with 1,023 phases

For equal priors and ordinary classification error, majority vote is
optimal since every matching sign contributes the same likelihood factor.
Exact binomial sums give the following rounded error rates.

| Actions | Moves | Readings | Error probability |
|---:|---:|---:|---:|
| 10 | 9 | 1 | 1 in 2,048 |
| 11 | 9 | 2 | 1 in 2,048 |
| 12 | 9 | 3 | 1 in 1.40 million |
| 14 | 9 | 5 | 1 in 860 million |

These are predictions of the specified sensor model. A different
price for movement, correlated noise or unknown candidate states can
change the decision problem. No claim about physical energy follows.

Run `sh atlas/check-full-depth.sh` and
`sh atlas/check-tests.sh -p test_full_depth.py`.
