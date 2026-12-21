# Relative signs select reusable operations

The [visible trigger](PHASE_TRIGGER.md) identifies a state in which all
eight magnitudes are at least 1/16. At that point a [ring](PHASE_RING_READ.md)
can mix the hidden amplitudes with eight zero auxiliaries. Each difference
of output intensities is a neighbouring product, with magnitude at least
1/256. Use this difference directly to control a fresh pair of real inputs.

For the selected neighbour pair, let v denote the difference plus a
control error of magnitude at most 1/512. Rotate the fresh pair by

    π × clamp(1/2 − 256v, 0, 1).

Then undo the mixing network. Positive products leave the new input
unchanged. Negative products negate both components. The control law
is continuous even between the two operating regions.

The same law handles every sign variant. For fixed error the gate
has a continuous path from identity, an inverse and constant total
squared amplitude. It restores all program and auxiliary amplitudes.
The theorem `repeated` covers any finite list of addresses, fresh data
and separately bounded errors. The output list matches the selected
operations and the original memory is returned exactly.

Even if one address is unavailable, the actions on (1,0) distinguish
the 128 relative-sign classes. This uses the mathematical equivalence
under global sign reversal established for the ring. The new operation
makes those relative signs consequential to subsequent data.

The model supplies a sign-sensitive coupling and holds the program
state available between calls. It does not derive how to write those
states, preserve them against drift, or realise the coupling in matter.
The error bound covers the control argument, not errors in the inverse
network. This is a reusable family of binary choices, with no claim
of universal computation.

Run `atlas/check-phase-control.sh` for [PhaseControl.lean](PhaseControl.lean).
