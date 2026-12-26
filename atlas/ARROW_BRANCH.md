# A sixth observation lets the clock carry a message

A stationary binary source presents a fixed-length contiguous clip, forward or reversed with equal odds. Perfect direction detection means no positive-probability clip also occurs backwards, including a clip that is its own reverse. The observer knows the allowed orientation.

| Length | Best possible accuracy | Freedom at perfect accuracy |
| ---: | ---: | --- |
| 1–3 | 50% | Impossible |
| 4 | 5/6 | Impossible |
| 5 | 100% | A six-step cycle with unknown phase |
| 6 | 100% | At least one freely chosen bit every six or seven steps |

The first two rows follow from [stationary balance](GAP_ALPHABET.md) and the [four-bit peak](ARROW_PEAK.md). This threshold concerns information in the visible record. A hidden system can keep doing something far more complicated.

## Five forces repetition

A five-bit palindrome has no identifiable direction. A six-bit palindrome would have its first and last five-bit windows reversed, also impossible. In an eleven-bit block avoiding these two kinds of palindrome, the third and ninth bits must agree. The finite implication is checked in Lean. Sliding the block gives period six from position two onwards, indexing from zero. Stationarity moves that equality back to the first two positions as well. Almost surely every window has positive probability under the common law, since there are only countably many positions.

Of the 64 possible six-bit seeds, the permissible ones are rotations of 110100 or its reversal. The two orientations cannot coexist in the same law. Uniform phase on either cycle achieves the bound. Every long record therefore carries at most the initial phase uncertainty once the law is known.

## Six permits a choice

Start with 01100. Append 101100 for a message zero or 0101100 for a message one. Either route ends at 01100 again. That marker occurs only at decision points. The next bit tells the reader which route was taken. The ten possible six-bit windows exclude all their reversals, including across arbitrary joins.

To make a stationary example, treat the five-bit suffixes as states. At 01100 choose each route with probability one half. At other states continue deterministically. Give each of the five shared states probability 2/13 and each of the four route-specific states 1/13. These weights balance incoming and outgoing flow. Each fresh choice contributes one bit, so the visible entropy rate is 2/13 bits per update. The last five outputs identify the state. This is an achievable rate, with no claim of optimality.

A displayed record can therefore identify direction perfectly and still carry an unbounded message. The extra observation is needed by the direction reader. It does not create the message or supply a physical arrow of time.

[Lean](ArrowBranch.lean) checks the eleven-bit constraint, period-six tail, edge overlaps, reversal exclusion and two distinct return routes. [Enumeration](test_arrow_branch.py) checks all eleven-bit blocks, all six-bit seeds and all 512 nine-bit messages. Stationarity and entropy-rate deductions are on paper. [Audit](check-arrow-branch.sh).

[Exact six-bit capacity](ARROW_CAPACITY.md) improves the example and proves an upper bound for arbitrary stationary sources.
