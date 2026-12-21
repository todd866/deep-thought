# One collective bit reveals a direction while hiding a height

In the [reversible chain](SLIP_CASCADE.md), replace all the recorded
heights after each update with the parity of the number of rotors at
height 1 or 6. Pulse the first rotor once as before. Each observation
is one bit computed across the whole chain. The local coupling still
uses neighbour heights.

## Exactly what survives

Each rotor starts in one of four prepared phases modulo 14.

| Starting height | Branch 0 | Branch 1 |
|---|---:|---:|
| 2 | 2 | 12 |
| 5 | 9 | 5 |

The branch label is chosen to be invariant under adding seven to the
phase. Given height it tells which way the rotor will move on a unit
advance. Without height it does not specify that direction.

[SlipParity.parity_prefix](SlipParity.lean) characterises indistinguishability.
Two preparations produce the same first k parity bits exactly when their
first min(k,N) branch labels agree, regardless of starting heights.
This is an equivalence between prefixes. The raw bit can include
contributions from earlier rotors.

* With starting heights known, N bits determine all N initial phases.
  No shorter fixed binary record works for every branch pattern.
* With heights unknown, even an infinite parity stream leaves all 2^N
  height choices possible. Each choice gives a different initial state.
* Every N-bit word is valid at each fixed height pattern. A single changed
  bit cannot be detected from that word alone. Later observations could
  add redundancy.

## Why it works

Ahead of the pulse, heights 2 and 5 both give zero. At the moving
boundary, adding one maps phases 2 and 9 to heights 3 and 4, while
12 and 5 become heights 1 and 6. Earlier sites have identical lamp
contributions for histories with the same earlier branches. Their
effects cancel when comparing the two parities. Half-turn shifts
preserve both the lamp and the neighbour's response rule.

For independent uniform height and branch labels the preparation has
2N bits of entropy. The first N outputs recover exactly N bits and
leave N bits unresolved. This describes an exact discrete model. The
global reduction, timing, and prior height calibration have costs outside
the record-length bound. It does not establish a single local sensor,
energy savings, or a biological implementation.

Run atlas/check-slip-parity.sh and python3 -B -m unittest atlas/test_slip_parity.py.
The numerical checks enumerate all four-phase preparations up to length
six and selected perturbations in a chain of length 100.
