# The population cost of an extra channel history

Take two finite populations of d-channel records with d ≥ 2. After
dropping any single channel, a bijection matches the remaining records,
including multiplicities. The matching may depend on which channel was
dropped. Individual identifiers are unavailable.

Call a value of a chosen channel active if it appears in a full record
whose count differs between the populations. Identical extra records
added to both groups cannot introduce an active value.

If the chosen channel has at least q active values, for q ≥ 2, the
minimum population size **per group** is q × 2^(d−2). For six channels,
the minimum rises from 32 to 48 to 64 as q rises from two to four.
The condition concerns one selected channel. It does not require q
alternatives independently on every channel.

## Why the bound is sharp

For each active value, choose a reference record with different counts.
The [mask argument](PATH_POP.md) supplies all 2^(d−1) patterns of
differences on the other channels while holding the selected channel
fixed. Different selected values require disjoint sets of records.
The two populations have equal size, giving the bound.

For attainment, enumerate every pair of a symbol a on a q-cycle and
a binary string of length d−2. The first channel stores a. The second
stores a or its successor according to the parity of the string plus
the population bit. The remaining channels store the string.

Omitting the first channel allows a cyclic relabelling for each string.
Omitting the second leaves identical inputs. Omitting a binary channel
allows flipping that hidden bit to compensate for the population bit.
With all channels present the two groups have disjoint records.

## Oscillator realisation

Assign each symbol a distinct positive integer frequency k and use the
circle path kt modulo one turn. All phases start together. Distinct
frequencies give different complete paths. The theorem uses exact
histories and places no bound on available frequencies or sampling cost.

[Lean proof](Alphabet.lean) · [Verification script](check-alphabet.sh)
