# A hidden bit halves the visible interaction size needed for parity

Consider the [128 valid eight-bit records](RANK_PARITY.md). Require every
valid record to have minimum energy zero and every invalid record to
have strictly positive energy. Count how many visible bits any one
additive term can depend on. This counts interaction order, independently
of physical distance or the number of terms.

| Available hidden states | Minimum visible bits in the largest term |
| --- | ---: |
| One fixed state | 8 |
| Two states of a hidden bit | 4 |

In the second row the largest term also sees the hidden bit, for five
bits total. The hidden state can adjust separately for each record.

## Why the change is exact

A term missing even one coordinate has identical sums over the valid
and invalid classes. Flipping the omitted bit pairs them without
changing that term. This holds term by term even if every term omits
a different bit. An eight-bit indicator of invalidity trivially suffices.

With a hidden bit, multiply the two branch energies. The product
vanishes on valid records and is positive everywhere else. In its
expansion at least one pair of terms must jointly cover all coordinates,
or the same equal-sums argument would apply. This proves the lower
bound of four. It requires no symmetry or polynomial assumption.

Split the record in half. Each half charges one energy unit if its
parity disagrees with the hidden bit, adjusting one convention for
an odd-parity code. Valid records have branch energies 0 and 2 in
some order. Invalid records have energies 1 and 1. Minimisation gives
the required gap. The argument extends to any finite nonempty bit set
with a half-size single-error-detecting code and a balanced split.

## What survives at finite temperature?

For inverse temperature β in units of the mismatch penalty, sum the
two Boltzmann weights for each record. A valid record has weight
1 + exp(−2β), an invalid one 2 exp(−β). Their difference is
(1 − exp(−β))², strictly positive for β > 0. These are unnormalised
weights. Equal mean energies can coexist with unequal thermal weights.

The construction assumes a designed energy function. It proves neither
spontaneous code formation nor equilibration or long-term memory in a
physical system. No novelty claim is made for the parity construction.

[Ten Lean theorems](ParityEnergy.lean) · Run `atlas/check-parity-energy.sh`.
See `sumBalance`, `needsCover`, `lower`, `localCost`, `minimum` and `advantage`.
