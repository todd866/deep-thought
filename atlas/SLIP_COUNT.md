# A sharp feedback delay for exact phase histories

Take the [14-phase driven rotor](SLIP_OPEN_LOOP.md) with known initial
phase. Count active moves only. On move t the observer chooses a binary
question about the new phase. The choice can depend on the time and
the answers through move max(0,t−D). Only the decoder has access to the
entire record at the end. The sensor carries no private phase memory.

**D = 6 permits exact decoding for every input. At D = 7 even the best
decoder succeeds on at most 255^n of the 256^n words of length 8n.**
Shorter delays can ignore extra answers. Longer delays impose stronger
constraints and therefore obey the same upper bound.

## The six-move reader

Use the already decoded phase at max(0,t−6) as an anchor. Ask for the
parity of the phase difference reduced modulo seven. A +7 move preserves
the residue, and a +1 move advances it. Across at most six moves it
cannot wrap past six. The answer distinguishes both successors of the
previous decoded phase. Lean proves this in window and perfect.
The decoder uses the current answer and earlier answers only. Thus the
anchor used by the sensor can be computed from its permitted prefix.

## The seven-move obstruction

Divide the drive into blocks of eight moves. Give an enhanced observer
the exact first six moves, one binary reading of phase seven and the
exact endpoint at move eight. The seventh question is chosen from all
earlier blocks before seeing any answers from the current block.

This record suffices to simulate a delay-seven reader. Reconstruct the
first six readings from the disclosed moves. At the seventh reading,
the last six bits are still unavailable to the question selector. Use
the recorded seventh answer. At move eight, the disclosed endpoint and
the permitted past suffice. Theorems waitSix, elapsed and simulate
verify the timing and slow applies the count to the simulated record.

After six moves the seven possible residues form a cycle. Every binary
labelling leaves an adjacent pair indistinguishable. Reach its predecessor
then exchange +1,+7 with +7,+1. The enhanced record is identical.
For each prior record, merge and compress therefore encode the new view
in at most 255 labels. same shows that the label sequence fixes the
whole enhanced record even with changes of policy between blocks.
A deterministic decoder can be correct on at most one word per record.
This gives ceiling and population. Independent random seeds can be fixed
before applying the count.

## Probability and scope

For independent fair moves, divide the successful word count by 256^n.
The probability of exact recovery is at most (255/256)^n. It falls
below one half at 1,424 moves and below 2% at 8,000. These are upper
bounds on whole-history success, with no claim about bitwise error or
a particular physical distribution. The counting proof is deterministic.
The unrestricted drive and the single binary reading per move matter.

A check on sharpness for the enhanced observer is to ask the same
residue-parity question throughout each block using its known starting
phase. The only seventh-move ambiguity follows six +1 moves. The two
choices rejoin for exactly one pair of eight-move words. Each starting
phase therefore yields 255 records. This attains the bound with endpoint
disclosure, which the ordinary delayed reader lacks. The Python tests
enumerate the one-block case for every starting phase and iterate those
counts through four blocks. Sharpness for the ordinary reader is open.

Run atlas/check-slip-count.sh and python3 -B -m unittest atlas/test_slip_count.py.
