# One joint answer closes the sixteen-program gap

Seven adaptive binary answers about one bank at a time can distinguish
[at most 112 programs](RANK_TREE.md) on a 12 × 12 grid. Allow one answer
to combine two threshold tests with OR and all 128 programs fit. The
encoding changes. This result concerns recorded answers, with up to
eight underlying comparisons, each using an opposing pair of readings.

## The seven-bit record

Two comparisons per bank identify a 3 × 3 block. There are sixteen
blocks. In each, assign the final three bits as follows.

| Local row / column | 0 | 1 | 2 |
| --- | --- | --- | --- |
| 0 | 000 | 001 | 100 |
| 1 | 010 | 011 | 101 |
| 2 | 110 | 111 | unused |

The fifth bit says whether either local coordinate is 2. This splits
eight occupied cells evenly. Inside the 2 × 2 square the remaining
bits are the row and column. Outside it, test whether the row is 2,
then read the other coordinate. The fifth bit is one joint output
formed from two local tests. The construction needs no physical coupling
between oscillators. It assumes the two tests can feed a common gate.

## Reliability and cost

Each local test inherits the [phase comparison guarantee](RANK_SEARCH.md).
The level in each bank must persist, while the gain, offset and timing
may vary within the bounds of that model. Every possible seven-bit
record names exactly one program. Any alteration of the completed record
therefore names a different valid program. There is no spare pattern
for error detection. The proof does not show a reduction in the worst-case
number of sensor readings, memory needed inside the gate, or energy use.

[Six Lean theorems](RankJoint.lean) · Run `atlas/check-rank-joint.sh`.
The kernel checks the finite table. The remaining results transfer it
to variable noisy readings, establish bijectivity, compare capacity and
prove the consequence of changing the final record.
