# Nine local readers need exactly thirteen broadcast bits at 10% tolerance

In the [shared-label model](SHARED_LABELS.md), a central encoder sees
nine arbitrary real offsets. Reader i gets the broadcast and its local
offset plus a bit, perturbed by an error of magnitude strictly below
1/10. The channel carrying the broadcast itself is exact. Each reader
must recover its own bit for every choice of offsets, bits and errors.

Three independent groups of three achieve the best possible fixed-length
binary cost, even compared with an encoder that combines all nine offsets.
This counts the final message only. The nine readers share a known
indexing scheme. Grouping does not force the encoder to exchange all
offsets across groups.

| Largest permitted independent group | Smallest nine-reader alphabet | Packed bits |
|---|---:|---:|
| One | 3⁹ = 19,683 | 15 |
| Two | 8⁴ × 3 = 12,288 | 14 |
| Three | 20³ = 8,000 | 13 |
| Any | Between 4,895 and 8,000 | 13 |

These are Cartesian products of the groups' output alphabets packed
together in one binary word. Sending three separately padded five-bit
messages would use 15 bits. The exact unrestricted label count is open.
A joint encoder can imitate any partition. The result shows that a
small-group implementation reaches the global bit optimum at this size.

## The three-reader code

Divide a period of length two into five equal bins. Site i has bin
floor(5vᵢ/2) modulo five. A label gives three starting bins

    (j, j+u, j+v), with 0 ≤ j < 5
    (u,v) in {(0,0), (0,2), (2,0), (3,3)}.

Each starting bin covers itself and the next bin cyclically. The 20
boxes cover all 125 triples. Reader i with starting bin a returns the
parity of floor(z + 1/10 − 2a/5) from its reading z. Two bins span 4/5
of a unit, leaving 1/10 on each side. Restricting the first bin to zero
leaves eight labels for two readers.

Twenty is minimal. No 20-label scheme can tolerate a larger uniform
radius, by the five-row bound in [the cyclic analysis](CYCLIC_BROADCAST.md).
For three readers alone the difference between 20, 24 and 27 labels
does not save a whole bit. Nine is the first population where optimally
packing independent groups of up to three beats using groups of up to two.

## Why twelve bits fail

If the remaining readers need at least k labels, sample the first offset
at 5k+2 equally spaced points in [0,2). Every sampled row needs at least
k labels. A label cannot occur at two indices differing by 2k+1 through
3k+1, because the same first reading could then represent opposite bits.

From the first index carrying a label, the possible relative indices
are 0 through 2k, then 3k+2 and above. Subtract 3k+1 from the latter.
No collision is possible, since distance 3k+1 was forbidden. Thus a label
serves at most 2k+1 rows. Counting row-label incidences and using integer
rounding forces at least ceil(5k/2) labels. Starting at one for no readers,
the bounds are

    1, 3, 8, 20, 50, 125, 313, 783, 1958, 4895, 12238.

At nine readers this exceeds 4,096. The three-trio construction fits
within 8,192. Therefore thirteen bits are necessary and sufficient.

## Scope and checks

This proves a possibility for modular organisation under a specified
observation rule. It does not predict a biological group size or include
the cost of forming the shared signal. The 10% threshold is relative to
the local separation between the two ideal readings.

[Lean](Trio.lean) proves the all-dimension lower bound, three-reader
optimality, a nine-reader decoder and the bit bounds. Run
`sh atlas/check-trio.sh`. [Fraction tests](test_slip_trio.py) cover every
bin triple, decoder edge cases and the group packing comparisons.
Run `sh atlas/check-tests.sh -p '*slip*.py'`.
