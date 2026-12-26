# Every fixed depth of ordered counts can miss a whole program

An observer keeps the exact number of occurrences of each ordered
pattern of length at most d. Positions must increase but gaps are allowed.
For example ABA contains AB once, BA once and AA once. The observer
does not retain the positions or a log of intermediate counter values.
This record is often called a subsequence deck, with all shorter decks
included here.

In the five-symbol example of [Order memory](ORDER_MEMORY.md), **for
every fixed d ≥ 1 there is one such record consistent with all 60 even
permutations**. This is a worst-case statement. The words can grow with
d. For a fixed word, reading patterns as long as the word identifies it.

## Small example and independent checks

Let A cycle 1,2,3 and B cycle 1,2,3,4,5. At depth one, six As and seven
Bs suffice. At depth two a shortest example has this record.

| Length | A | B | AA | AB | BA | BB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 6 | 10 | 15 | 28 | 32 | 45 |

The four pair counts sum to 120, the number of pairs of positions.
At length 15 the largest class realises 59 permutations. The search
tracks all products at each triple (number of As, number of Bs, number
of ABs). Appending B adds the current number of As to the last count.
These three integers determine all four pair counts. The maximum cannot
decrease with length because appending the same letter to a class
preserves agreement and acts bijectively on the products.

Gemini drafted the dynamic program. Direct enumeration independently
checks the 16-letter witness. The finite search and the base example
are Python checks, separate from the abstract Lean theorems.

## Why the construction continues

Suppose one fixed tally can realise every transformation in G. This
holds for a finite perfect group when words generate it, by the
[commutator theorem](OrderMemory.lean). Choose one recipe per element
from this tally. Let the common recipe length be m.

Suppose blocks U and V agree on pattern counts through length d. In UV
a pattern occurs either wholly inside a block or across the join. In a
crossing occurrence of length at most d+1, both parts have length at
most d. Their counts therefore agree after exchanging the blocks. The
two within-block contributions also have the same sum. Hence UV and
VU agree through d+1. This survives adding identical context on either
side.

Replace each letter in every original recipe by a depth-d block
implementing that letter. The new words are reorderings of the same
blocks and still implement their intended transformations. Starting
from depth one gives length m^d. For the example, 13^d is an upper bound,
not a minimum. At depth two it gives 169 where 16 suffices.

## What this means for memory

Even if the record is freely available, exact recovery of the program
requires at least |G| private states. Storing the product suffices. For
the five-symbol example that means 60 states, or six binary cells.
This concerns which transformation is ready to act on any future input.
A single fixed input has only five possible outputs.

The obstruction survives repeated observation at block boundaries.
For any two equally long sequences of encoded programs, the cumulative
counts through d agree after each complete block, including patterns
crossing boundaries. A detector reading after every letter could recover
each arriving letter by differencing the single-letter counts. Sampling
resolution and correlation order are distinct resources in this model.

This does not establish a universal limit for arbitrary measurements.
A tailored register could update the permutation directly. There is
no claim that dynamics spontaneously produce the code or that these
counts model every physical correlation.

Run atlas/check-hidden-order.sh for [the proofs](HiddenOrder.lean) and
python3 -B atlas/test_hidden_order.py for the finite checks. The Lean
statement uses d = k+1. The tests also construct all 60 words at depths
one through three and check the counts directly.
