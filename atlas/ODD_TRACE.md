# Watching forever cannot recover the parity of the starting update

Take the square-barrier wave at highdimensional revision df1ba57b8.
An observer sees both registers at every site from zero through k²,
starting from an unknown update t. Give the observer every subsequent
frame, exactly, with frame numbers relative to the start.

For every b and every residue r modulo 2ᵇ there is a starting update u
with that residue and exactly the same infinite movie. In particular no
decoder can always tell whether recording began on an even or odd update.

## Reason

The movie repeats after P = lcm(1,3,…,2k−1) updates. P is odd. The
Chinese remainder theorem gives u equal to t modulo P and to r modulo
2ᵇ. Every corresponding pair of frames then agrees. The global orbit is
injective, so choosing a different residue from t gives a different world
state. This is a statement about possibilities, with no probability law.

For k = 4 the period is 105. Start at 0, 105, 210 or 315. Every frame
through site 16 agrees across runs and the starting residues modulo four
are 0, 1, 2 and 3.

## Topological consequence

Give the orbit the topology of agreement on finite nonnegative prefixes.
Every neighbourhood of every orbit point contains all starting residues
for each finite b. Parity is therefore defined by the global orbit index
but nowhere continuous in this topology. This last deduction is on paper.
It does not address a clock initialised at a known origin, an observer
whose spatial coverage grows without bound, or physical time.

[OddTrace.lean](OddTrace.lean) proves the arithmetic and decoder results.
Run atlas/check-odd-trace.sh and atlas/check-odd-wave.sh. The second
script reads the four pinned wave sources from a local highdimensional
repository and checks the application to HistoryOdd.oscillation.

[Preparation sensitivity and prior art](WAVE_AUDIT.md)
