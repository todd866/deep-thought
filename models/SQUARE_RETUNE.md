# A comparison at tick two replaces the early sample

Use the [two-rotor game](SQUARE_ROTORS.md) with eight samples per rotor, **all during play**. Allow the two players to adjust their own identical readers using earlier shared sensor bits. The adjustment never uses the row, column, messages, answers or private randomness. Both players perform it locally. The game itself still allows Alice one binary message to Bob each round.

The first two sample pairs are the earliest prefix that can determine the remaining schedule for eight rounds of perfect play and exact message privacy. One bit computed from the first rotor's first two samples suffices. The chosen angle is used only at tick seven. The delay can therefore be five sample periods.

## Why the first sample pair cannot suffice

Allow the entire future schedule of both sensors to depend on the first pair of readings. Within a given first-pair branch each initial phase is confined to a half-open semicircle and all remaining cuts are fixed. Each additional semicircle test contributes at most one interior boundary there. At tick $t$ there are at most $t$ histories per rotor in this branch, even if the two phases are correlated.

Across the four first-pair branches this gives at most $4\cdot8^2=256$ joint histories. The [private-play bound](SQUARE_REUSE.md#one-fresh-bit-per-round-is-necessary-and-sufficient) forces equality, with every history having probability $1/256$. In each branch all eight by eight combinations occur. At tick seven each side has at most seven prefixes, so each has a prefix with two extensions. Pairing them gives a seventh-tick atom of mass at least $4/256$, exceeding the permitted $1/128$. This includes the zero-feedback case. The same argument does not apply after two samples because a second observation can distinguish cells inside the first semicircle.

## One conditional angle

Both phases advance by $-3/16$ turn per tick from independent uniform starts. At tick $t$ subtract the reference offset from the current phase and report whether the result modulo one is in $[1/2,1)$. All table entries are in sixteenths of a turn.

| Tick | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| First rotor reference | 0 | 0 | −2 | −3 | −3 | −2 | 0 if the first two readings differ, otherwise −3 | 0 |
| Second rotor reference | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Pull the first rotor's cuts back to its initial phase and reduce their positions modulo eight. Through tick six these positions are 0, 3, 4, 6, 1, 5. The two missing positions are 2 and 7. The first two readings differ exactly on the first three cells of each half. On those histories the seventh test cuts at 2. On the others it cuts at 7. Each possible initial phase is in the branch whose cut resolves its remaining ambiguity. This gives 16 distinct prefixes by tick seven. Freezing either choice gives only 14. This comparison concerns the reference angles above. It does not claim that a particular number of distinct angles is necessary.

Label the initial cells as in the [fixed-reader construction](SQUARE_ROTORS.md#exact-causal-construction), using the half bit followed by the three-bit index in a list. For the first rotor use the list $(0,3,1,2,4,5,6,7)$ within each half. For the second retain $(0,3,4,5,1,2,6,7)$. The first rotor supplies one more label bit at ticks 1, 3, 5 and 7. The second supplies its bits by ticks 1, 4, 5 and 8, for use at 2, 4, 6 and 8. Interleaving gives a uniform eight-bit pad. The [implementation](square_retune.py) decodes from prefixes alone. No initial phase is supplied to the decision rule.

With uniform cell midpoints and perturbations strictly below $1/32$ turn at each sample, the first two readings stay unchanged. Consequently the reference decision also stays unchanged. All remaining cuts are on grid boundaries, so the same margin holds throughout. The [tests](test_square_retune.py) replay every pad word, both frozen controls and every eight-sample sign pattern near the error bound for the adjusted sensor.

The physical change is a switchable observation direction on one rotor. The two initial phase distributions and reversible rotation laws are unchanged. The additional access comes from using an earlier observation to select a later one.

[The precision bound](SQUARE_PRECISION.md) shows why the midpoint preparation matters. Exact private play robust to arbitrary state-dependent starting offsets requires separated phase support, even with unrestricted access to the displaced phases.
