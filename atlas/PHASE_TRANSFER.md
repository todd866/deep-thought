# Where the missing distinction goes

Take the [stored rotation](PHASE_PROGRAM.md) task with two complex data
registers. The first is visible. The second starts at zero. A continuous
writer starts from one common memory and ends with a record for each
unit phase z. A continuous controller must return zx in the visible
register on every completed write and every unit input x.

Suppose the controller preserves Euclidean distances for each memory.
Then for some writer state, the outputs for inputs +1 and −1 coincide
in the visible register. **Their entire separation of 2 must appear
in the second register.** Projecting onto the first register gives
the earlier collision theorem. Squared distances add, leaving 4 in
the second register (`fullTransfer`). This concerns distinguishability
of two inputs. The common visible value need not be zero.

The same necessity holds during execution, even with no writer
(`duringGate`). Suppose a family of distance-preserving gates depends
continuously on both the gate parameter and the requested phase, starts
at the identity and ends at the correct visible rotation. Half the visible
difference between the two outputs starts at 1 and ends at z. If it
never vanished, its direction would contract the circle. Thus some
program must move the entire distinction out of sight during execution.

## A reversible implementation

For the two-probe memory p let w = 1 + t(read(p) − 1), with t the gate
parameter. Use the coefficients

    a = 2w / (1 + |w|²)
    b = (1 − |w|²) / (1 + |w|²).

The map (x,y) ↦ (ax − by, bx + conjugate(a)y) preserves squared
amplitude because |a|² + b² = 1. It is continuous and bijective
even for partially written memories. At t = 0 it is the identity.
At t = 1 with a completed write it gives (zx, conjugate(z)y).

For the completed program z = −1 the following snapshots are exact.

| Gate parameter | Visible | Spare |
|---|---|---|
| 0 | x | 0 |
| 1/2 | 0 | x |
| 1 | −x | 0 |

This swap occurs during gate execution. The general theorem leaves
the program and instant of transfer unspecified. Squared amplitude is a mathematical invariant here.
No physical energy budget or dissipation law is assumed.

Run `atlas/check-phase-transfer.sh` for [PhaseTransfer.lean](PhaseTransfer.lean).
