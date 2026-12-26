# A clock with one passive register

[Peak Reserve](PEAK_RESERVE.md) prepared a clock using only correlations, with both registers available during the update. What if one register stays fixed and the other cannot read it? Allow a joint readout. Assume deterministic input-dependent permutations of the active register, no external step index, and the [same peak contract](PEAK_MEMORY.md) through prefix length N including a final query. Every active value must be possible at launch with at least one passive partner. This last condition follows from a uniform active marginal.

## Two snapshots reveal the input

Fix any active value b. Choose a partner a that could start at b. From this start, advance reaches a peak, retreat a dip. The same reader using a must distinguish those results. Hence U(b) and D(b) differ everywhere, including at later visits. Given two consecutive active values, compare the second with U applied to the first. Equality means advance. This requires knowing the updates and observing adjacent steps.

Thus one snapshot can be independent of the entire input history while two reveal the intervening symbol exactly. Gemini identified the effect in the permutation construction. The Lean theorem `pair_read` extends it to every detector under the assumptions above, even without injectivity.

## Cost of the passive constraint

Write F for Fibonacci numbers starting at 0,1. For N ≥ 2 the active register alone needs at least 2 F(N+1) states. This exceeds the unconstrained logical minimum M = F(N+2). At N=20 the comparison is 21,892 versus 17,711. These are alphabet sizes, not bit counts.

Every dip must be repaired by advance. Since retreat is onto and every launch value has a partner, advance has no fixed point. Fix a launch b and its passive partner. Both b and U(b) are distinct ready states for horizon N−1 with this same reader. Apply [the packing bound](PEAK_STARTS.md) to these two starts. In particular, two registers of M values each cannot implement the earlier scheme with one register passive under full support.

For N=2 the general bound is four. Exhaustive permutation search excludes sizes one through five and finds six sufficient. It tests the most permissive readout by allowing each launch its own passive label and checking whether the reachable peak and dip sets ever overlap across prefixes. At N=2 the construction below also achieves six active values with uniform marginals. Larger N may admit substantial savings over that construction.

## Preserving preparation cost

Take a minimal logical detector on M states, with ready state s. Sample a uniform permutation b of those states and fix the passive address a = b⁻¹(s). The logical state is the entry b(a). For each input update every entry by its logical permutation T, so b becomes T ∘ b. This update never consults a. Reading the flag requires both registers.

For any fixed history, the active table stays uniform over M! permutations by bijectivity. The address stays uniform over M labels by symmetry under swapping two addresses. Assume the input history is independent of the initial random table. Initially each table selects exactly one address. The joint distribution is uniform on M! pairs out of M × M!, so the preparation cost relative to independent uniform registers is exactly ln M nats. The table has much larger storage demands. No energy for implementation or physical locality of the table update is inferred.

If the active register must support **all** permutations of M logical states with a fixed decoder and one table covering every logical value, M! is optimal. Distinct permutations must give distinct updated tables because some address distinguishes them. This stronger contract goes beyond the two clock inputs.

## Verification

[Lean](PassiveClock.lean) proves the lower bound, two-snapshot test, absence of fixed points, lifted detector correctness, equal address counts and the universal permutation bound. The preparation cost follows by counting. Run `atlas/check-passive-clock.sh` and `python3 -B atlas/test_passive_clock.py`. The [tests](test_passive_clock.py) include the N=2 search and enumerate all launch tables and legal length-N histories through N=3.
