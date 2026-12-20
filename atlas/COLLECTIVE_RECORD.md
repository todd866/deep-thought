# A bit stored across an entire population

Prepare n ≥ 1 binary cells uniformly among strings with even parity. To write a bit, flip one fixed cell if the bit is one. This operation is reversible given the input. Counting the ones modulo two recovers the input exactly.

Leave out even one cell and every observed string has the same probability for either input. For example, with three cells, 000, 011, 101 and 110 all represent zero. Every pair of positions shows each possible pair once. Flipping the first cell changes the full answer and leaves those pair distributions unchanged.

[Lean](CollectiveRecord.lean) proves this for any finite abelian group G. A shift at one omitted coordinate carries each sum class bijectively onto any other. Hence every statistic ignoring that coordinate has the same expectation as under independent uniform cells (blind). A uniform input restores the uniform pooled law (pooled).

Each class occupies 1/|G| of the configurations. Its divergence from uniform is ln |G|. With equal cell configuration energies, the excess free energy is therefore kBT ln |G|, regardless of population size (freeCost). This compares distributions. It does not price the apparatus, preparation procedure or heat dissipated during a write. See [record balance](RECORD_BALANCE.md).

## What breaks the record

An additive disturbance preserves the reading exactly when its components sum to zero. For independent binary flips of probability p, the probability of reading correctly is

    (1 + (1 − 2p)^n) / 2.

Each flip reverses the parity sign. Independence multiplies the mean signs (flipLaw and survival). At p = 0.01, accuracy drops from 98.02% for two cells to 56.63% for 100. Paired flips always preserve the reading. The joint error law matters even when individual error rates agree.

This example separates how widely a record is distributed from its resilience. It makes no claim that biological systems implement parity.

Run sh atlas/check-collective-record.sh and python3 -B -m unittest atlas.test_collective_record from the repository root.
