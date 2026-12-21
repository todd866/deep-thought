# How much timing precision does a second input buy?

For 128 programs, measure the largest guaranteed absolute timing error as
a fraction of the window length. Each coordinate can err independently
and all errors must be strictly smaller than the stated radius.

| Input design | Radius | Reason |
| --- | ---: | --- |
| One duration | 1/256 | [Sharp single pulse bound](PULSE_PACKING_LIMIT.md) |
| Two durations carrying separate groups of four and three bits | 1/32 | The four-bit group limits both |
| Two durations decoded jointly | 1/24 | 128 labels fit in 12 × 12 cells, but exceed 11 × 11 |
| Seven durations, one bit each | 1/4 | Seven parallel binary writers |

The joint design gains a factor of 4/3 over the separate groups. Each
duration can select one of twelve levels. Assign each program a distinct
pair of levels and read the pair together. Sixteen pairs remain unused.

## Why even an irregular arrangement cannot improve the guarantee

In a window of length T, place q equally spaced interior marks with
spacing T/(q+1), including the gaps at the ends. If twice the radius
exceeds that spacing, every allowed interval contains a mark. Every
m-dimensional error box then contains a grid point. Two programs sharing
one point would demand different outputs from the same decoder. Thus at
most q^m programs fit. This works even for a decoder using all coordinates.

## Verification scope

[PulseBox.lean](PulseBox.lean) proves the bound (capacity), composes equal
width cosine writers (parallel), constructs codes from grid injections
(gridCode), and proves the exact two-input optimum for seven bits (twoInputs).
The table combines these results with the one-input theorem. The joint grid
decoder is an existence proof using classical choice. An [explicit relative phase decoder](PULSE_RANK.md) now achieves the same
margin with ideal comparisons. Physical realisation remains open. No energy, clock independence or biological assumptions
are derived here.

Run `atlas/check-pulse-box.sh` from the repository root.
