# Every finite observer sees a registration that never happens globally

Launch a semi-infinite chain of trits at zero. The first increments modulo three. Each other trit increments if its old left neighbour is 2, otherwise it exchanges 0 and 2, fixing 1. All update together. A detector fires when all cells it watches read 1.

**Every finite prefix fires. The full chain never fires at any finite tick.** The all-ones configuration is in the closure of the forward orbit in the product topology. Every neighbourhood specified by finitely many coordinates contains a prefix hit. The configuration itself lies outside that orbit. This is a statement about a particular launch, since all ones is a valid initial state.

For k cells the first hit is exactly (3^k−1)/2. Thus one, two, three and four cells first agree at ticks 1, 4, 13 and 40. Each detector fires again every 3^k ticks. At tick t even the first t+1 cells cannot all agree on 1, as their first hit is still ahead. The quantifiers matter. For every finite set there is a tick of agreement. No single tick works for every finite set.

## Why this mark matters

By the [midpoint theorem](MIDPOINT_CLOCK.md), recording at zero and at this pattern simultaneously maximises the two-reading determinant for each calibrated half-turn duration 3, 9, …, 3^k. Its magnitude is at least √3/2. The local update depends on a one-bit comparison. Detecting agreement across a prefix still needs access to that prefix. The model assumes synchronous updates and supplies no physical mechanism for instantaneous global detection.

A [travelling detector](DIAGONAL_READ.md) removes the simultaneous inspection assumption at a delay of one tick per link.

## Proof and scope

[Lean](RelayStream.lean) uses zero-based last index n = k−1. It first launches at all ones. The last cell's trace from tick k is exactly the [relay word](TRIT_INDUCTION.md). Three passes rotate the downstream trit through all three values. Induction establishes the prefix period and rules out earlier returns. After (3^k+1)/2 ticks the prefix reads zero. The key step uses the fact that any odd-length prefix of the paired word takes a trit starting at 2 to 0.

Shifting each finite prefix to its zero mark gives consistent histories on overlaps. The resulting single infinite trajectory starts at zero and obeys the original update rule. The statements `finite_hit` and `no_global_hit` quantify over this same trajectory. The topology observation follows on paper. The full-cycle cellular automaton has [published precedent](https://link.springer.com/article/10.1007/s10955-025-03529-3). No priority claim is made for the marker.

Run `atlas/check-relay-stream.sh` and `python3 -B atlas/test_relay_stream.py`. Gemini drafted the independent simulator. We added the exact phase offset and word checks. The tests compare every configuration through nine cells.
