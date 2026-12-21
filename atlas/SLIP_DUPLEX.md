# Changing the question on the second tick

The [single-detector chain](SLIP_RETURN.md) used to report each answer
twice. Keep the same pulse, rotor dynamics, cleared cyclic wire and
detector. Change the Boolean question asked at each tap after an update.

* When the site is scheduled to move, is its new height 1 or 6?
* When it holds still, is its height 4 or 6?

The moving and holding groups already alternate. No extra clock signal
or advance knowledge of the starting heights is needed.

## Exact separation

For N ≥ 1 rotors prepared independently at phases 2, 5, 9 or 12, the
first 2N one-bit readings determine the entire initial configuration.
Every binary record of that length occurs exactly once. This attains
the fixed-length binary minimum for the 4^N possibilities. One corrupted
bit always gives another valid word. The duplicate check is gone.

With the same wire and initialisation, **no fixed memoryless Boolean
function of each local phase can achieve that deadline**, even with a
different function per site. This comparison includes access to the
full local phase. It excludes taps with memory, neighbour inputs or
access to the update schedule.

## What the detector sees

On first activation the local phase p has a neutral height. The two
questions applied to its advanced and then held value give

| Phase just before activation | New height | First bit | Second bit |
|---:|---:|---:|---:|
| 2 | 3 | 0 | 0 |
| 5 | 6 | 1 | 1 |
| 9 | 4 | 0 | 1 |
| 12 | 1 | 1 | 0 |

Earlier half-turns can change p from its initial value. When comparing
two preparations that agree before site i, all those earlier controls
agree. The phase difference at i therefore survives until activation.
Later sites are still silent on the relevant return paths. Earlier taps
toggle both candidate signals equally. Consequently the first unequal
site i gives different pairs at detector ticks 2i+1 and 2i+2, counting
sites from zero. Those bits need not literally equal the table entries.

For fixed taps, successive samples at odd t and t+1 coincide whenever
N ≤ t < 2N. Along their paths every active tap sees the same held phase
in both samples. Extra positions beyond the rotor chain contribute zero.
In particular the last two bits match, excluding a bijection.

[Lean](SlipDuplex.lean) proves both claims and the inverse update.
The experiment is a designed noiseless discrete system. Signal transport,
local sensing and a prepared wire are physical resources outside the
binary record bound. No energy or spontaneous code formation claim follows.

Run atlas/check-slip-duplex.sh and python3 -B -m unittest atlas/test_slip_duplex.py.
The Python decoder tries four phases per site given the decoded prefix.
