# A reversible return path to one detector

The [global parity calculation](SLIP_PARITY.md) combined signals from
the entire chain at once. Here one boundary detector reads one bit
per update. The same half of the preparation is identifiable, with
an exact round-trip delay and an automatic check on recording errors.

## Local mechanism

Keep the [pulsed chain](SLIP_CASCADE.md) and add a cyclic wire of 2N+1
bits, initially zero. The first N positions run along the chain. Fold
the rest back as a passive return leg. On each update

1. Advance the rotor chain by the given alternating rule.
2. Move each wire bit one position toward decreasing indices, wrapping
   at zero. At each rotor, toggle the arriving bit if the new height
   is 1 or 6.
3. Read position zero without altering it.

The map machine is a permutation even with arbitrary initial wire bits.
Undo the toggles, reverse the shift and invert the rotor update. The
readout theorem uses the cleared wire. There are local taps everywhere
and no instantaneous sum or separately scheduled tap selection.

## Exact observation law

Number sites from zero. When preparations agree on all earlier branch
labels and differ at i, the first unequal detector bit arrives at tick
2i+1. The moving boundary reaches i at tick i+1. Its first distinguishing
flash takes i more shifts to reach zero. The earlier taps have identical
effects on the returning bits, even if the initial heights differ.

[SlipReturn.record_by_time](SlipReturn.lean) proves equality of the
records through tick t exactly when the first min(N, floor((t+1)/2))
branch labels agree. With known starting heights, all phases are
therefore recovered at tick 2N−1. Without them the independent half-turn
ambiguities persist. This is a latency statement for this apparatus.

## Repeated measurements

During the first 2N updates, readings 1 and 2 match, 3 and 4 match, and
so on. Along each even arrival path the contributing rotors held their
positions relative to the preceding arrival. The extra wire length
prevents an earlier output from recirculating in this window.

Every N-bit word occurs on the odd ticks for every fixed height pattern.
Thus the valid records of length 2N are exactly the pairwise repetitions.
For N positive their minimum Hamming distance is two. A single flipped
detector bit is detectable. The pair alone cannot identify which reading
was wrong. A fault upstream can affect both readings together.

The system is discrete with a supplied clock, a designed activation rule
and ideal noiseless transport. Logical invertibility makes no assertion
about the physical costs of preparing, reading or clearing the apparatus.

Run atlas/check-slip-return.sh and python3 -B -m unittest atlas/test_slip_return.py.
The tests reverse the full state, enumerate all four-phase preparations
up to six rotors and check selected first differences in a 100-rotor chain.
