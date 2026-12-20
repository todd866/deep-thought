# What can a disturbed record recover?

A fair bit hidden from every proper subset of binary cells forces [uniform strings and a parity decoder](BLIND_RIGIDITY.md). One flipped cell reverses that decoder. If the observer knows that exactly one flip occurred, they can restore the original bit perfectly without locating the flip.

The critical uncertainty is whether the disturbance changed the label.

## Exact recovery limit

Start uniformly on a nonempty finite state space. Draw a disturbance e and a cue c with joint probability w(c,e), independently of the initial state. Each disturbance permutes the states and either preserves every binary label or exchanges the two labels everywhere. Adding a binary error pattern to a parity record satisfies this condition.

For each cue c let A(c) and B(c) be its joint masses with preserving and reversing disturbances, respectively. The optimal probability of recovering the original label from the final state and cue is

    ∑ max(A(c), B(c)) = 1 − ∑ min(A(c), B(c)).

The sums range over cues. For any fixed disturbance, reindexing by the permutation leaves the final state uniform. Consequently the observed state cannot refine the odds of reversal given the cue. Keep the observed label when A ≥ B and invert it otherwise. Perfect recovery requires and suffices that no cue mixes positive masses of both types.

[Lean](RecordRecovery.lean) checks the reindexing, optimality over randomised decisions, attainment, loss, perfect recovery criterion and binary action. The theorem future permits any subsequent trace computed from the final state and cue, including an infinite sequence. A surviving environmental memory or a measurement of earlier states can supply extra evidence and must be included in the model. Restoring a plausible configuration alone does not establish recovery of the original label.

## A bit can disappear and return

Draw two fair reversal flags with probability t of agreeing, independent of the initial state. The theorem paired verifies the marginals and the optimal final accuracy max(t,1−t) without a cue. After one step the best accuracy is 50%. After two steps it is 50% for independent flags and 100% for identical flags. The latter requires the second disturbance to retain a correlation with the first. It cannot be modelled by fresh randomness applied only to the intermediate state.

For independent stages with both cues retained, theorems advantage and compose show that twice the optimal accuracy minus one multiplies across stages. Two independent 90% stages give 82% final accuracy. A stage with no advantage wipes out the product.

These results apply to the stated finite model. They make no assumption about the physical origin of the correlations.

Run sh atlas/check-record-recovery.sh and python3 -B -m unittest atlas.test_record_recovery.
