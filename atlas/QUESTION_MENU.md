# Counting the question as well as the answer

The [adaptive decoder](ADAPTIVE_READ.md) asks a single yes-or-no phase
question. How much communication does that require if the sensor cannot
see the two registers?

[QuestionMenu.lean](QuestionMenu.lean) gives a sharp condition. The
observer selects one of Q requests from the register readings. The
sensor sees only that request and the current gain and returns one of
R possible answers. For deterministic recovery of the last three bits
at every age from eleven onward, the exact condition for R ≥ 1 is

    Q (R − 1) ≥ 5.

| Request choices | Reply choices | Fixed request bits | Fixed reply bits | Total |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 0 | 3 | 3 |
| 2 | 4 | 1 | 2 | 3 |
| 3 | 3 | 2 | 2 | 4 |
| 5 | 2 | 3 | 1 | 4 |

The minimum total is three bits. Reducing the return channel to one bit
is useful when the question can be chosen locally or the two directions
have different costs. It costs an extra bit with separate endpoints and
fixed message widths. This accounting excludes the register measurements,
calibration and computation. It gives no thermodynamic cost.

## Why five distinctions are necessary

Take six ages in order, 11, 12, 13, 14, 15 and 18. Each row below gives
an exact pair of register readings (z, −z). At those same readings the
first age shown can produce one suffix and every later listed age can
produce the other. The suffixes are in chronological order.

| z | First age | First suffix | Other ages | Other suffix |
| ---: | ---: | ---: | --- | ---: |
| 0.663 | 11 | 101 | 12, 13, 14, 15, 18 | 001 |
| 0.896 | 12 | 111 | 13, 14, 15, 18 | 011 |
| 0.919 | 13 | 111 | 14, 15, 18 | 011 |
| 0.9314 | 14 | 111 | 15, 18 | 011 |
| 0.93961 | 15 | 111 | 18 | 011 |

Each request must reserve one reply for age 18. Two rows using the
same request must receive different answers at their first ages,
because the earlier row must distinguish its first age from the later
one. Thus each request can handle at most R−1 rows. The argument allows
arbitrary answer functions, even with an exact gain reading.

## How to attain the bound

Group the five ordered gain cutoffs into blocks of at most R−1.
The observer requests the block containing the comparison it needs.
The sensor reports how many thresholds in the block the gain has
reached. This determines the requested comparison without revealing
the precise threshold to the sensor. The proof covers exact gain.
The same grouping reproduces the comparison on a noisy reading within
the [previously verified tolerance](GAIN_SENSOR.md).

Run `sh atlas/check-question-menu.sh` and `sh atlas/check-tests.sh -p test_menu_lower.py`.
