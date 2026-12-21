# A change from 50% to 90.5% validity invisible to seven adaptive reads

Use the [hidden-bit energy](PARITY_ENERGY.md) on eight visible bits.
Draw a single record from equilibrium and hold it fixed. A reader can
choose each bit from all previous answers, repeat coordinates, and stop
early. For any such deterministic reader, every completed transcript
shorter than eight reads has the same probability at all inverse
temperatures β. In particular, a reader limited to seven reads sees
identical distributions in these two ensembles.

| Inverse temperature in penalty units | Probability of a valid record |
| --- | ---: |
| 0 (uniform reference) | 50% |
| log 19 | 90.5% |

## How the global preference stays hidden

Flip an unread bit. This keeps all observed values fixed and swaps
validity. The two unnormalised weights sum to (1 + exp(−β))² regardless
of the observed values. The same factor cancels in the partition
function. Consequently any observable that ignores one specified bit
has exactly its uniform-cube expectation.

The adaptive case needs a further step. Different paths may leave
different coordinates unread. Fix a reachable answer transcript.
Its answers determine its sequence of queried coordinates. Flipping a
coordinate missing from that path preserves the entire transcript,
so the pairing works separately for each possible short transcript.

In arbitrary finite dimension the probability of validity is

    (1 + ((1 − exp(−β)) / (1 + exp(−β)))²) / 2.

This is a parity interaction in a designed equilibrium model. The result
does not cover joint parity probes, the hidden bit, time correlations,
or measurements that perturb the system. A known-valid record permits
[erasure repair](RANK_PARITY.md). Here validity itself is uncertain.

[Eleven Lean theorems](ParityThermal.lean) · Run `atlas/check-parity-thermal.sh`.
See `invisible`, `adaptive`, `validProbability` and `exampleRates`.
