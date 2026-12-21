# Two moving phase references can read 128 labels

The [two-input bound](PULSE_BOX.md) is attainable with relative phases.
Each bank compares one rotating vector with eleven reference directions
at multiples of π/12 from 1 through 11. The signed area of each pair
is positive exactly when the pulse phase has passed that reference,
within the open half-turn used here. Count the positive areas.

Write label a from 0 through 127 as a = 12u + v by quotient and remainder.
Use the centres (2u+1)π/24 and (2v+1)π/24. For example, 97 gives digits
8 and 1. Each count recovers its digit under independent timing errors
strictly below π/24. Return 12 times the first count plus the second,
reduced modulo 128 to define an output even outside the code.

Each bank can rotate by its own arbitrary angle at readout, provided its
references and signal turn together. Signed area is unchanged. The two
banks need no shared absolute phase in this model.

The 4/3 gain over assigning four bits to one input and three to the other
comes from using twelve levels per input. The comparisons are local to
each bank. No interaction between banks is needed before combining the
counts. This example therefore gives no evidence that collective dynamics
are necessary for the gain.

[Seven Lean theorems](PulseRank.lean) cover signs, counts, digit bounds,
robust decoding, rotation invariance, moving readout and optimality.
Run `atlas/check-pulse-rank.sh`. The model assumes ideal phase preparation,
exact sign tests and integer arithmetic. The [noise extension](RANK_NOISE.md) bounds additive errors before sign tests.
Settling dynamics and a physical implementation of the counter remain open.
