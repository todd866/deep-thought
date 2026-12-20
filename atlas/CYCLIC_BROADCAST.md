# One shared label for any finite number of local readers

In the [local readout model](SHARED_LABELS.md), reader i knows its index,
a broadcast label and its own noisy scalar measurement of an unknown offset
plus a bit. The encoder sees the offsets without the bits. For n readers
the least number of labels allowing some positive uniform tolerance is

    M = 2^(n+1) − 1.

The construction works for all absolute errors strictly below 1/(2M) of
the local signal separation. Separate scalar labels would use 3^n possible
tuples at that same tolerance. For n ≥ 1 the shared label takes n+1 fixed
binary digits. This counts only the final broadcast.

| Readers | Separate tuples | Shared labels | Guaranteed open radius |
|---:|---:|---:|---:|
| 1 | 3 | 3 | 1/6 |
| 2 | 9 | 7 | 1/14 |
| 3 | 27 | 15 | 1/30 |
| 4 | 81 | 31 | 1/62 |
| 10 | 59,049 | 2,047 | 1/4,094 |

Both the alphabet size and the open radius at that size are sharp
for every n ≥ 1. With the minimum alphabet the **best possible radius**
falls exponentially with group size. The result assumes arbitrary offsets,
a shared error-free label and one local scalar measurement per reader.

## Keeping the tolerance fixed

For each positive integer q with δ > 1/(4q+2), define

    K(0) = 1
    K(j+1) = 2 K(j) + floor(K(j)/q) + 1.

Every code supporting uniform open radius δ needs at least K(n) labels.
The strict inequality matters. For example, with δ = 1/30 we may take
q = 8. Taking q = 7 would incorrectly exclude the 15-label construction
for three readers.

| Ten readers | Lower bound | Achievable count |
|---|---:|---:|
| δ = 1/4094 | 2,047 | 2,047 |
| δ = 1/30 | 3,010 | 10,125 |
| δ = 1/12 | 7,362 | 24,000 |
| δ = 1/10 | 12,238 | 24,000 |

The second upper bound groups readers as 3+3+3+1 and broadcasts a tuple
of four cyclic labels, with 15³ × 3 choices. The last two upper bounds use three [trios](TRIO.md) and a singleton,
with 20³ × 3 choices. The 1/10 lower bound uses the stronger incidence
argument in that note. The last three intervals are bounds on the unknown
optimum. They illustrate why a comparison of group sizes needs a common
error requirement.

### Why the lower bound grows

Fix one reader's offset x. Let S(x) contain all labels the group may
use at that x. Each such set needs at least k labels to serve the other
readers. Two sets must be disjoint whenever their offsets differ from a
unit separation by less than 2δ. Otherwise opposite bits could yield
the same local observation and the same label.

Write t = 1/(2q+1). Consider rows at x+2jt for j from 0 to q. Between
successive rows insert the row at x+1+(2j+1)t. Neighbouring rows are
disjoint, including the last and first. Consecutive even rows both
avoid a common middle row, so at most M−2k labels can be lost at each
such step from an alphabet of size M. After q steps all the initial
labels must be gone. Hence k ≤ q(M−2k).

Equality would force the first set to stay unchanged under a sufficiently
small shift. Indeed its union with a nearby row still avoids both
neighbours and obeys the same size bound. Chaining small shifts through
one unit would then give identical disjoint nonempty sets. Thus the
inequality is strict, giving the recurrence above.

At the minimum alphabet take q = 2^n−1. Any radius strictly above
1/(2M) then forces at least one more label. The construction below
attains the matching open radius.

## Local decisions

Use zero-based indices. Start with all M candidate labels. Site i bins
its own offset v as b = floor(Mv/2). It keeps k exactly when

    (b − 2^i k) mod M < (M−1)/2.

After every site has filtered the candidates, broadcast the smallest
survivor. Any visit order gives the same result, including repeated
visits. Each reader returns the parity of

    floor(z + 1/(2M) − 2·2^i k/M)

using its own reading z. The label selects a consecutive window of
bins modulo M. Its width is 1−1/M in measurement units, leaving enough
space for the stated errors. The integer number of periods cancels in
the parity.

## Why at least one label survives

Work backwards from the last reader. Initially all integers are legal.
Keep an increasing periodic sequence of legal suffix labels with 2P−1
points per period M and consecutive gaps equal to 1 modulo 2P. At the
next reader, cut the sequence at twice the start of its allowed window.
Parity alternates, so among the first 2P−2 points there are P−1 even
ones. The unused final point ensures the selected points stay strictly
inside the required upper endpoint after halving. Divide by two. Consecutive
gaps are now 1 modulo P. The closing gap obeys the same rule because
P divides M+1. Repeat until one candidate remains per period. This proves
existence even though local filtering need not explicitly run the recursion.

## What the biology analogy would require

A tissue analogue would need local constraints, a physical way to combine
them, and a shared signal each site could interpret locally. The model
assumes fixed offsets during selection, distinct site indices, known group
size and reliable access to the evolving candidate set. A literal bit mask
would require M bits. No communication, energy or time saving for the
whole procedure follows from the smaller final alphabet.

[Durant and colleagues (2017)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5443973/)
reported that outwardly normal planaria could have distinct bioelectric
states and later regeneration outcomes. That motivates distinguishing
hidden state from observed form. It does not establish this encoding rule.

## Verification

[Lean construction](CyclicBroadcast.lean) and [lower bound](SlipSchedule.lean).
Run `sh atlas/check-cyclic-broadcast.sh` to check the construction against
the same localRead definition as the lower bound and the sharp converse.
Run `sh atlas/check-slip-schedule.sh` for the converse axiom audit, including
`cycleCost`, `fixedLower`, `minimumRadius` and `tenReaderFloor`. See the
[odd-cycle checks](test_slip_radius.py). Run `sh atlas/check-tests.sh -p '*slip*.py'` for [exact tests](test_slip_cyclic.py),
including exhaustive coverage through four readers up to cyclic translation,
samples through ten and repeated site visits.
