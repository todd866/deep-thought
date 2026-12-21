# A reusable rotation from stored phase

Suppose a memory starts in a common state and is written continuously
as a function of time and a unit phase z. A later controller sees only
that memory and fresh data x. Its task is to return zx for every unit x.
The [two-probe writer](PHASE_PROBES.md) is one such memory.

## Why a single complex data register fails

If the controller always outputs a unit phase, each fixed x suffers a
half-turn error for some z (`phaseOnly`). Allowing the output to move
through the complex plane seems to remove that difficulty.

But follow the outputs for inputs 1 and −1 throughout the space of
partially written memories. If they always differ, normalising their
difference gives a continuous phase. It starts constant and ends at z,
which would contract the circle. Hence **some unfinished memory
makes the two inputs collide** (`collision`). This holds for any
continuous controller, including nonlinear ones. The obstruction
requires reversibility even on partially written memories. With a
promise of completed writes only, ordinary multiplication by the
decoded complex number already works on those inputs.

## Two complex data registers suffice

Use the stored complex value a to control three shears. Add a times
the second register to the first, subtract the conjugate of a times
the updated first from the second, then repeat the first shear.
For unit a the result is (ay, −conj(a)x). First running this block
with −1 and then with z gives

    (x,y) ↦ (zx, conj(z)y).

Every shear is reversible even when the memory decodes to zero.
Scaling the shear coefficients together gives a continuous path from
the identity. With y initially zero it returns to zero after every
completed use. The same memory used n times produces zⁿx (`reuse`).

This counts complex data registers separately from the two circle
probes storing the program. It establishes a family of selectable
rotations. The model assumes exact values and unrestricted shear
couplings. It makes no claim of universal computation, energy
conservation during the gate, or a physical mechanism for hysteresis.

Run `atlas/check-phase-program.sh` to audit [PhaseProgram.lean](PhaseProgram.lean).
