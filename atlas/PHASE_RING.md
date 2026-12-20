# One closed loop halves the available permutations

On eight labels, take the same ordered 28 swaps as in the
[phase-switch construction](PHASE_SWITCH.md). Each switch fires when
its two binary phases differ. Share the right phase of each switch
with the left phase of its successor.

| Layout | Binary phase positions | Reachable permutations |
| --- | ---: | ---: |
| Independent pairs | 56 | 40,320 |
| Open chain | 29 | 40,320 |
| Ring | 28 | 20,160 |
| Ring with an extra comparison that swaps a label with itself | 29 | 40,320 |

**Any 27 switch decisions can be prescribed freely on the ring.**
Every pattern on those positions extends to a legal setting. Yet the
ring excludes every odd permutation. This statement concerns which
firing patterns are possible. It makes no assumption about frequencies,
and an observer who knows the closure rule can infer the missing bit.

## The mechanism

Walk along the chain starting at either phase. Keep that phase to skip
a swap and flip it to fire. This compiles any independent settings into
a chain. Each actual swap changes the sign of the permutation. Hence
the endpoint mismatch records exactly the sign, regardless of how the
swaps overlap or in what order they were performed.

Closing the chain identifies the endpoints. Every even permutation
already achievable on the open chain survives. Every odd one disappears.
For a universal wiring on at least two labels this divides the count by
two because multiplication by one fixed transposition pairs the two
classes. A single self-swap comparison can absorb an endpoint mismatch
without changing any label. This restores every program and shows why
the assumption of genuine swaps matters.

For the local result, leave any one switch unspecified. Propagate the
required phase differences from the two ends towards that gap. Its two
phases are now fixed, so the gap connects the two pieces. This works
for every possible gap and even for prescribed unequal endpoints.

## Verification and scope

[PhaseRing.lean](PhaseRing.lean) proves the chain construction in
`thread`, arbitrary missing-switch completion in `fillGap`, and the exact
criterion for any genuine swap wiring in `endpoint` and `exactRoutes`.
`universalChain` applies it to the triangular wiring. `closeLink` and
`bypass` prove the self-swap control. [PhaseSwitch.lean](PhaseSwitch.lean)
proves distinct swap endpoints in `properFabric`.

Run `sh atlas/check-phase-switch.sh` and `sh atlas/check-phase-ring.sh`.
An independent enumeration with `python3 -B atlas/check_phase_ring.py`
tracks reachable permutations and the last phase for two to eight labels.

This uses ordinary parity on a cycle. The link to the research programme
is a precise example of a global constraint invisible in every proper
subset of switch decisions. Binary phases are freely set subject to
sharing. The model assumes no physical process for writing or maintaining
them and gives no evidence for spontaneous locking.
