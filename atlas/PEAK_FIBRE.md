# What must survive a return to the same place?

Take the [peak detector](PEAK_MEMORY.md) with a visible integer position, initially zero. Each advance U adds one and each retreat D subtracts one. Both act by permutations of the complete state. There are no consecutive retreats. After each prefix through length N a fixed readout says whether the next advance would set a new high. A fibre is the set of complete states sharing one visible position.

## Reversing motion versus reversing everything

After +− the detector is at zero, below the previous high of one. After −+ it is also at zero, now at its high of zero. The next advance gives different results. Thus DU and UD must disagree at launch. In particular D cannot be the inverse of U on the whole system. An exact reversal of the complete state would also reverse the record.

This distinguishes two uses of reversibility in the programme. [Return Rhythm](RETURN_RHYTHM.md) permits signed paths to retrace. A detector remembering the excursion must change something outside the part being exactly retraced. The following calculation counts that requirement even when the position is free to read.

## How many hidden alternatives?

Among length-n histories with k retreats, choose k nonadjacent slots. There are C(n+1−k,k) choices by subtracting 0,1,…,k−1 from their increasing slot numbers. Each ends at n−2k. [Rewind](PeakMemory.lean) recovers the whole word from the final state and length. Hence every choice needs a distinct state in the same fibre.

Restrict further to histories ending in an advance. There are C(n−k,k) such choices, obtained by appending + to a length-(n−1) history. Now the position, number of registrations, highest position, and current flag all agree. The order of earlier moves still has to survive.

| Moves | Retreats | Position and high | Distinct states at that high, at least |
|---:|---:|---:|---:|
| 10 | 3 | 4 | 35 |
| 20 | 6 | 8 | 3,003 |
| 100 | 28 | 44 | 75,553,695,443,676,829,680 |

These are capacity bounds. They do not imply that the histories are equally likely or that an experimenter can observe the complete state.

## Sharp width when only position is supplied

The minimum uniform number of hidden slots per integer position is

    W(N) = max over 0 ≤ 2k ≤ N+1 of C(N+1−k,k).

For N=20 this is 5,005 slots. The larger figure allows both flags and maximises across positions. The length-N count proves necessity. Here is the matching construction on paper.

At each reachable position pad histories on the left by as many −+ pairs as fit within N. Each pair returns to zero at a peak, so legality and the final flag are preserved. At one position all histories have the same parity of length. Their padded representatives therefore all have length N or all have length N−1. Either layer fits in W(N) by the count above and monotonicity in n at fixed k. Assign a slot per representative.

For each position and sign, prescribe transitions only on prefixes shorter than N where the move is legal. Histories sharing a representative differ by leading −+ pairs. Appending the same move and padding again gives the same target representative. Conversely if the targets agree, delete the common final move and pad again to recover the common source representative. Thus each prescribed map is a partial injection. Complete it arbitrarily to a bijection between neighbouring fibres, including unused slots. Since position shifts bijectively for each sign, these local completions give global permutations. The integers are unbounded here. This measures hidden width given position, not total state count.

## Checks

[Lean](PeakFibre.lean) verifies the path count, legality, displacement, order obstruction, impossibility of exact undo and both fibre lower bounds. The matching width construction is separate. [Tests](test_peak_fibre.py) build the padded permutations through N=16 and check equal highs after a final advance for all prefixes through length 18. Run `atlas/check-peak-fibre.sh` and `python3 -B atlas/test_peak_fibre.py`.
