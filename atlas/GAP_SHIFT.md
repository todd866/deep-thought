# Same writes and same first gap, opposite long-run behaviour

The [swap machine](REGISTER_ECHO.md) replays its history after a gap. Change only the gap branch, apart from null endpoint conventions. Both machines are bounded, invertible and preserve uniform area. Both give the same law for every initial run of ordinary writes up to the first gap. Under uniform area one is almost surely periodic and the other produces an almost surely nonperiodic record.

## The replacement

Measure both coordinates in units of 1/32 and use [0,32). For symbols 0, 1 and 2 the three old inverse branches are

    fᵢ(x) = 1 + 11i + x/4.

For a gap use f₃(x) = x/4 plus an offset of 0, 8, 16 or 24 according as x lies in [0,4), [4,16), [16,28) or [28,32). This fills the four gaps exactly. The same input formerly causing a swap now records that a gap occurred.

Every y has a unique decomposition fᵢ(t). Update (x,y) to (fᵢ(x),t). The inverse swaps coordinates, applies the update and swaps back. Each affine piece contracts one direction by four and expands the other by four. The four branches partition the interval, so uniform area is preserved. The half-open convention assigns boundary points uniquely. Away from the countable union of boundary preimages, the ordinary writes coincide with those of the original machine until the first gap.

## What the record can distinguish

For uniform y and any measurable tail set B, the set of points with first symbol i and tail in B is fᵢ(B). Its length is one quarter of the length of B, including for the piecewise gap branch. Iterating gives probability 4⁻ⁿ for every prescribed n-symbol word. Hence the symbols are independent and uniform. Any fixed infinite word has probability zero, and there are only countably many eventually periodic words. The same argument applies to the binary gap flags since the largest n-flag probability is (3/4)ⁿ.

With independent uniform initial coordinates, the two machines agree on every pair of consecutive gap flags. Following a successful write the remaining tail is uniform. Following a first gap the swap exposes the independent other coordinate, while the new machine exposes a uniform tail. Both have probability 1/16 of two gaps in a row.

**Three consecutive gaps separate the models.** In the swap machine two gaps restore the starting point, guaranteeing the third. In the replacement the third has conditional probability 1/4. The probabilities of three gaps are therefore 1/16 and 1/64. Both machines still give probability (3/4)ⁿ for n uninterrupted ordinary writes.

The replacement is a variant of a baker map. Its deterministic dynamics unpack information present in the initial coordinates. The new rule does not generate independent randomness from a finitely specified starting state. It also leaves the earlier bound on uninterrupted ternary writing intact.

[Lean](GapShift.lean) checks the branch ranges, both coding inverses and reversibility. The area and infinite-record arguments are on paper. [Tests](test_gap_shift.py) enumerate all 4,096 six-symbol words, check the branch boundaries and compare three-flag counts. [Axiom audit](check-gap-shift.sh).

## Infinite records checked directly

[GapLaw.lean](GapLaw.lean) links the second coordinate of the actual machine at each update to the gap flag sequence. It bounds the Lebesgue length of starts producing any particular n-flag prefix by 32(3/4)ⁿ. This includes prefixes chosen to imitate arbitrarily long periodic behaviour. The first coordinate is unrestricted.

Every fixed infinite binary record therefore has a null set of starting coordinates. A finite introductory word followed by any finite repeating block can be specified by two lengths and finitely many bits. Taking the countable union over all such choices still gives length zero. The conclusion holds for any starting law whose second marginal is absolutely continuous, including correlated initial coordinates. The exact independence calculation above is stronger than the upper bound needed for this proof and remains a paper argument.

Run [the gap-law audit](check-gap-law.sh) for the measure proof.
