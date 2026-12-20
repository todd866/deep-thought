# When adding coordinates shortens memory

At 1% additive disturbance per coordinate per tick, one coordinate can
guarantee three recent bits, eleven coordinates can guarantee eleven,
and twelve coordinates can guarantee only ten. These are worst-case
guarantees over arbitrarily long runs in a specific serial memory.

## The model

Start D real coordinates at zero. Write one bit per tick, cycling through
the coordinates in order. The active coordinate uses x ↦ (x + 2b)/3.
Then every coordinate, including idle ones, receives an additive error
of absolute value at most ε. The errors can differ freely. Read the
whole vector exactly at a known round boundary. The input is unrestricted.

[BankNoise.lean](BankNoise.lean) proves the exact condition for some
positive width to protect the latest L consecutive bits after any number
of complete rounds containing at least L bits.

    L ε ≤ 1/9

For ε > 0 the maximum length is floor(1/(9ε)). Width L always attains
a feasible positive target L. The comparison allows different numbers
of coordinates and equal noise bounds per coordinate. It does not hold
the total disturbance budget or the cost of the apparatus fixed.

## How the proof works

Consider a coordinate with i ticks before its update and j ticks after
it in each round. Then D = i+j+1. Noise before the update contracts by
three. All remaining noise enters directly. The exact disturbance range
per round is ±wε where w = i/3 + j + 1. Every value in that interval is
reachable by applying a constant error through the round.

By the [scalar depth theorem](SUFFIX_NOISE.md), retaining the latest
k+1 writes on this coordinate requires and suffices that wε ≤ 3⁻⁽ᵏ⁺²⁾.
The oldest of these writes is at position A = kD+j+1 counting backwards
from the readout. Lean proves A ≤ w × 3ᵏ, hence Aε ≤ 1/9. Apply this
to the oldest bit of any requested window, even a partial round.
Conversely, with D = L each coordinate needs only its latest write.

The formal specification asks each coordinate to determine its own
required bits. Since inputs and disturbances vary independently, a
collision on one coordinate can be extended to the entire vector by
holding the others fixed. The tests check such full-vector collisions.
Shared drift, corrective coupling and parallel writes change the problem.

For D = 12 and ε = 0.01, the bit at position A within the latest round
has w = (12 + 2A)/3. Position ten passes wε ≤ 1/9 and eleven fails.
The decline comes from the serial schedule and noisy waiting. It gives
no general law for biological populations or physical dimensions.

Run `sh atlas/check-bank-noise.sh` and `sh atlas/check-tests.sh -p test_bank_noise.py`.
