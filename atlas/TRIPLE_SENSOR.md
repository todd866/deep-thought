# Catching a third switch at no extra bit cost

For n positive binary sites, the [pair detector](PAIR_SENSOR.md) needs
at least n + 1 record values. Catching every change at one, two or three
sites with no false alarms requires at least 2n values. With b binary bits,
[Lean](TripleSensor.lean) proves the exact condition 2n ≤ 2^b. The observer
sees all selector tags after saving its input record.

| Sites | Bits for up to two | Bits for up to three |
|---:|---:|---:|
| 7 | 3 | 4 |
| 8 | 4 | 4 |
| 9 | 4 | 5 |
| 1,024 | 11 | 11 |

At every power of two, the spare capacity in a minimum whole-bit pair record
can cover triples too. `noExtraBit` compares existence at each budget.
The record itself may have to change.

## Why geometry forces the bound

Take all n words with a single 1. Make a second copy by toggling site zero
in each word. The two sets are disjoint by parity. Within either set two
different words differ at two sites. Across sets they differ at one or three.
A shared record for any two words would let the switched response of one
mimic the unchanged response of the other. Thus even a nonlinear detector
must distinguish all 2n words. This argument uses the actual selector tag
equality from `PairSensor.response`.

## Why the bound suffices in bits

Number sites from zero. Save the parity of the active sites' count together
with the XOR of their indices. Recompute both from the response and compare.
Parity catches every odd number of switches. Two distinct indices have
nonzero XOR. At eight sites this uses one parity bit and three index bits.
The earlier labels 1 through 8 used four bits but missed the triple 1,2,3.

This is the extended Hamming construction applied to the diagnostic cube.
The guarantee concerns detection. It does not locate all switches or cover
arbitrary molecular states. Four simultaneous flips at indices 0,1,2,3
preserve both components. The earlier statistical trial bound has a
different observation model and permits errors.

Run `sh atlas/check-triple-sensor.sh` and
`sh atlas/check-tests.sh -p 'test_slip_triple_sensor.py'`. The latter covers
280,582 word and nonempty switch-set combinations through ten sites, plus
the four-site control and translated neighbourhood checks.
