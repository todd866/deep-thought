# Direction from a single retained flag

The [binary record](GAP_PREDICTION.md) of the bounded reversible machine gives no clue to playback direction. Keep the same dynamics and uniform starting law for the second coordinate. After one update, read the gap flag of **both** coordinates at every step. Keep their labels fixed during playback.

The first register now shows exactly the preceding flag of the second. Write the resulting frames as

    (b₀,b₁), (b₁,b₂), (b₂,b₃), …

The middle bit is shared across each boundary. A clip such as 00, 01, 11 passes the overlap test. Played backwards it fails at the first boundary. Neither individual channel beats chance, since each alone has the same independent flag law. The comparison requires adjacent frames and knowledge of which channel holds the previous flag.

## Exact success probability

Choose playback direction independently with equal odds, using a fixed odd number 2n−1 of frames, n ≥ 1. Test each direction for overlap. At least one passes. Both pass exactly when every underlying bit equals the bit two places later. In this case the frames form a palindrome, so even an observer who knows the source law must guess.

The 2n underlying flags have n even and n odd positions. Each group must be constant. The four possible words have total probability ((3/4)ⁿ + (1/4)ⁿ)² under the [exact extension law](GapPrediction.lean). Thus optimal accuracy is

    1 − ½ ((3/4)ⁿ + (1/4)ⁿ)².

| Frames | Either channel alone | Labelled pair |
| ---: | ---: | ---: |
| 1 | 50% | 50% |
| 3 | 50% | 80.47% |
| 5 | 50% | 90.43% |
| 9 | 50% | 97.16% |
| 19 | 50% | 99.84% |

Even lengths require a separate likelihood calculation. For example 01, 10 and its reverse come from 010 and 101, which have different probabilities.

## Where the arrow comes from

For the machine the reversing operation exchanges the two coordinates. Reverse playback **and** swap the labels within every frame, and the result is precisely the overlapping pairs of the reversed bit word. That word has the original probability. The observer is back at 50%.

This is an operational direction relative to a known memory channel. It uses an asymmetry in the observation protocol. It establishes neither entropy production nor the emergence of an absolute direction of time. The observer still receives an ordered clip.

[Lean](GapArrow.lean) verifies the machine's retained bit, overlap, period-two condition, palindrome implication and the four word masses. The optimal classifier argument and label-exchange interpretation are on paper. [Exact enumeration](test_gap_arrow.py) compares both likelihoods for every word through 13 frames and checks the exchanged labels. [Axiom audit](check-gap-arrow.sh).
