# How much of a memory must survive registration?

In the [paired reader](GAP_ARROW.md), the two channels show consecutive values from an independent, identically distributed sequence. Keep the channel labels fixed and reverse the order of the recorded frames. How small can the record be and still reveal direction?

| Inputs used at each update | Output alphabet | Can reveal playback direction? |
| --- | ---: | --- |
| One flag | Any | No |
| Two consecutive flags | Two symbols | No, for every fixed rule |
| Two consecutive flags | Three symbols | Yes |
| Three consecutive flags | Two symbols | Yes |

These are sliding windows with a fixed deterministic rule and no other memory, timestamps or choice of when to record. The positive examples use the [register's flag law](GAP_PREDICTION.md), where 0 means ordinary and 1 means gap. The negative result for pairs holds for any finite input alphabet and any independent, identically distributed input law.

## Why a binary pair rule fails

Let P(w) be the probability of output word w. Leave one output unconstrained between u and v. The two sides use disjoint input positions, so

    P(u0v) + P(u1v) = P(u) P(v).

Induct on the number of zeros. All-ones words are palindromes. Solve for P(u0v) and reverse the construction. Each term on the right has fewer zeros, so its probability is unchanged. This proves equality for every length. The argument applies to any binary process satisfying the displayed separation identity.

## The third symbol

Report A for 1 followed by anything, B for 01 and C for 00. The pair AC comes from 100 with probability 9/64. CA is impossible. In Lean the rule uses the complementary input convention, true for ordinary. For k disjoint triples of underlying inputs the probability of missing this witness is (55/64)ᵏ.

## One more flag of memory

Keep binary output. For each successive triple report 1 precisely for 000 or 011. Then

    000011 → 1101

is the unique way to produce 1101. The reverse 1011 is impossible. A forward witness occurs with probability 81/4096 on six fresh input flags. Over k disjoint six-flag blocks, the chance of missing every such witness is (1−81/4096)ᵏ. Scanning the entire clip for either orientation therefore gives accuracy tending to one under fair presentation.

Four output positions are minimal for any stationary binary process. Stationarity balances incoming and outgoing triple probabilities at 00 and 11, giving P(100) = P(001) and P(011) = P(110). All remaining triples are palindromes. Marginalising gives the shorter cases.

The arrow comes from the ordered roles of the inputs to the readout. An observer needs no timestamp to spot the forbidden reverse, but the rule itself distinguishes earlier and later flags. This is a limit on representing temporal direction, not a derivation of a thermodynamic arrow.

[Lean](GapAlphabet.lean) proves the separation argument, the finite-input probability recurrence, both witnesses and the three-position obstruction. The repeated-block estimates are paper deductions. [Independent tests](test_gap_alphabet.py) count the example words and all sixteen Boolean pair rules through eight output positions. [Axiom audit](check-gap-alphabet.sh).
