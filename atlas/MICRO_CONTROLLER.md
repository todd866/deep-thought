# A steady command can require hidden motion

The [block controller](AUTO_MIRROR.md) prescribes two involutions K and J.
K preserves the emitted command. A whole block updates the controller by
J after K. Can a fixed network perform the intermediate updates on its own?

## Two consecutive stationary midpoints force a short cycle

Suppose K fixes the starting controller state y. The next block starts
at Jy. If K fixes that too, the following block starts at J(Jy) = y.
Thus a controller on an orbit of least period greater than two must
change internally at least once in every two consecutive midpoints.
The emitted command stays constant throughout each block, including
the midpoint. For instance, on the repeating word AAB, K sends AAB to
ABA, leaving A visible. J then sends ABA to ABA. The next K changes
ABA back to AAB, again leaving A visible.

## Implementation

Give each joint memory and controller label a path of length 2L+1
in crossing steps, L positive. Position zero is blank. Crossing out
of position L applies the selected memory pairing and K. Crossing out
of position 2L applies the base pairing and J and returns to zero.
All remaining crossings simply advance. Position describes a physical
port in the abstract graph. The wiring theorem identifies this rule
on every port with two fixed perfect matchings applied in succession.

After k blocks the joint state agrees exactly with k applications of
the previous block law. For any nonpalindromic word of length m the
constructed memory reaches its paired value with the controller and
position restored after m(2L+1) crossings. The full site partner is
unreachable at every crossing count. The memory projection hides the
controller distinction.

The wiring and initial state encode the program. The proof assumes
repeated traversal. It supplies neither a physical driving law nor a
mechanism for selecting this wiring. The short-cycle bound concerns
this two-involution architecture. It gives no thermodynamic cost.

[Lean proofs](MicroController.lean) and [independent graph checks](test_micro_controller.py).
Run `atlas/check-micro-controller.sh` and
`python3 -B -m unittest atlas.test_micro_controller`.
