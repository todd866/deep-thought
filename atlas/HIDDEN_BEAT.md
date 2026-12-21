# A recoverable beat invisible to every lower-order sample

Choose a period n ≥ 2. Pin a binary potential to zero every n sites.
All other potentials are independent fair bits. Observe only the XOR of
each potential and its successor. Choose the initial phase uniformly.
Translations preserve this ensemble, since they permute phases and
reindex the independent bits. The ordering and spacing are inputs to
the model. This is phase recovery, not the origin of time.

## Every sample smaller than n is exactly fair

For each fixed phase, any k < n distinct readings have all 2^k patterns
with equal probability. Separation in time is unrestricted. Therefore
such a sample neither distinguishes the process from fair independent
noise nor updates the prior over phases. In particular a period four
process hides its phase even from arbitrary triples of times.

The Lean proof indexes the pinned sites at multiples of n. An arbitrary
initial phase corresponds to starting the observations at an offset.
For each sampled edge find an unsampled edge in its block. Flip the
potential bits between the two edges. This leaves all pins untouched
and changes only those two readings. Combining flips gives a bijection
between the finite seed sets producing any two observed patterns.
Finite horizons suffice for every finite set of sample times.

## How long does it take to synchronise?

Try each of the n possible boundary offsets. For each, test m consecutive
blocks of n readings for even parity. The XOR inside one block telescopes
to the XOR of its two boundary potentials. The true offset always passes.
A wrong offset passes precisely if its m+1 boundary bits agree. There are
two such columns out of 2^(m+1), and different offsets use disjoint bits.
Thus the probability of a unique survivor is

    (1 − 2^(−m))^(n−1), using (m+1)n−1 readings.

When unique, the phase is certified under the model. For n = 4, m = 8
the probability is 98.83% after 35 readings. For n = 1000, m = 17 it is
99.24% after 17999 readings. No fixed m guarantees uniqueness in every
run. Before phase recovery an arbitrary n-bit window has even parity
with probability (1+1/n)/2. Once aligned, every complete block has
even parity and its last reading follows from the preceding n−1.

These numbers concern a known spacing with no errors. No implication
of thermodynamic benefit follows. As in the memory example, a richer
joint law can hide behind identical short observations. Here even
arbitrarily long lags cannot rescue a fixed lower order of measurement.

Run atlas/check-hidden-beat.sh for the eight Lean results on telescoping,
the pass criterion, column counts and equal finite seed counts. The
translation to stationary probabilities and independence of disjoint
columns is on paper. Run python3 -B atlas/check_hidden_beat.py for
19752 finite seed and phase cases, checking all subsets of size n−1
and all offsets for n = 2 through 4 and m = 1 through 3. Gemini checked
the reasoning and the extra n−1 readings needed to test every offset.

## Selecting spacing from a local cost

The previous construction imposed a spacing. Here an integer cost C
selects the preferred spacing without specifying a period in the local
rule. This is a ground-state calculation on a spatial lattice. Unit
spacing and a direction along the lattice are supplied. No elapsed time
or dynamics are needed to compare configurations.

Put markers on a ring with at least one marker. At each site height h is
the number of steps since the last marker. Valid neighbours increment
height by one or reset it to zero. Each site pays 2h+1 and each reset
costs C. Thus a gap of length L costs L²+C. For positive k and

    k(k−1) < C < k(k+1)

the unique preferred gap length is k. If k divides the circumference,
the equally spaced configurations minimise energy, with phase free.
For other circumferences the same lower bound need not be attainable.
The proof is additive. The excess of a single gap above the reference
energy density, multiplied by k, factors as

    k(L²+C) − (k²+C)L = (L−k)(kL−C).

At C = k(k+1) the excess becomes k(L−k)(L−k−1). Any ordering of gaps
k and k+1 then attains the bound. A fixed length can contain an
exponentially large set of minimum-energy patterns.

### A clock and an encoding in the same family

At C = 16, length 36, the only optimal spacing is four. If marker
positions pin the binary potential above, and all unpinned bits are
fair and independent conditional on the layout, this supplies a period
four for the hidden-beat model. At C = 20, length 36, one can instead
encode four arbitrary bits using 4,5 for zero and 5,4 for one. All
sixteen encodings have the same energy and length with a marked start.
The construction extends to m bits in length m(2k+1). The pairing
convention and starting point are supplied to the decoder.

Moving the middle marker of a pair by one site interchanges the two
encodings. Their energy difference is zero even away from the tie,
although away from it these pairs need not be global minimisers. If
that move is allowed, the model supplies no energetic protection for
the bit. Equal endpoint energy neither prices the physical work of
writing nor guarantees a zero transition barrier. In contrast, shifting
one marker between equal gaps k ≥ 2 by one site costs two energy units.

The model compares admissible layouts. It does not show that a system
reaches a minimiser, retains order at positive temperature or evolves
a reader. The height cost and coupling of markers to the potential are
assumptions. The geometry supplies a candidate beat and a separate
condition for losing its rigidity.

Run atlas/check-beat-selection.sh for ten Lean theorems on local sums,
the optimality criterion, encoding, decoding and marker moves. Run
python3 -B atlas/check_beat_selection.py for 393204 comparisons over
rooted layouts of lengths 1 through 15, six target spacings and two
costs per spacing. Gemini independently checked the threshold formula.

## Geometry can protect an otherwise unprotected bit

Represent one bit by the order of a pair of gaps k and k+1. Keep the
pair boundaries fixed and restrict each copy to these two orientations.
The preceding marker calculation makes the two orientations equal in
energy. Now couple copies with cost J > 0 for every disagreeing nearest
neighbour pair. A legal step flips at most one copy. For a path between
the two unanimous states, measure the largest excess energy along it.
The barrier is the minimum of this maximum over all finite paths.

With n² copies in an open line the barrier is J. In an open n by n
square, n ≥ 3, it is exactly (n+1)J. The number of copies and per-bond
cost are identical. The square uses 2n(n−1) bonds and the line uses
n²−1. Even dividing the barriers by the respective total bond budgets
leaves the square ahead by a factor (n+1)²/(2n).

The line changes by sweeping one boundary from end to end. In the
square a row-major sweep leaves at most one horizontal mismatch and
at most one vertical mismatch per column. To prove necessity call
a line full when it is all ones. Below n+1 mismatches the following
property persists from the blank state. If any row is full, all other
rows are blank, and likewise for columns.

Indeed, the first simultaneous full row and full column cannot appear
from a state satisfying that property. If a full line already existed,
an untouched blank parallel line would prevent the crossing. Otherwise
the old rows and columns would all have to be mixed, costing at least
2n. With a full row and no full column, each column costs at least one,
so every row is constant. A single flip cannot produce two full rows
from the allowed predecessor. This rules out even paths that backtrack.

This is a domain-wall barrier for a specified state graph. It is not
a memory lifetime, a write cost, or proof of spontaneous code formation.
Allowing simultaneous flips, mobile pair boundaries or missing bonds
would change the problem. A growing barrier resists intentional rewriting
by the same moves as well as unintended changes.

Run atlas/check-beat-barrier.sh for seven Lean results covering the
lower bounds, the square sweep and the line sweep energy. Run python3 -B
atlas/check_beat_barrier.py for exhaustive sublevel connectivity on
4, 9 and 16 copies. The 2 by 2 square is exceptional with barrier 2J.
Gemini reviewed the invariant and the cases required for its induction.

## A finite-temperature guarantee for a readable bit

Test the coupled square under a particular thermal dynamics. At every
attempt choose one of the n² sites uniformly. Propose flipping its bit.
Accept if the number E of disagreeing bonds does not rise. For an increase
of d bonds accept with probability z^d, where 0 < z < 1. The usual
temperature parametrisation is z = exp(−J/(k_B T)). Rejections count
as attempts. All times below are numbers of attempts.

Use the following conservative decoder. Say a configuration passes the
zero test if every all-one row has only zeros outside it, and the same
holds for columns. For the one test interchange zeros and ones. Reject
energy above n and reject when neither test passes. At energy at most
n the tests cannot both pass for n ≥ 3. Otherwise neither colour could
have a full line, forcing all rows and columns to be mixed and at least
2n disagreements. Let S be the low-energy region passing the zero test.

From all zero, failure here means leaving S even once, including a
rejected reading. The observer can read the configuration at any
attempt. By complement symmetry the same guarantee holds for one.
The test presumes error-free access to the sheet. No cost of the read
or modification of the state by the read is included.

### Why the boundary is enough

The unnormalised weight w(x) = z^E(x) is stationary. For distinct
neighbours w(x)K(x,y) = z^max(E(x),E(y))/n² is symmetric, and rejected
proposals complete the diagonal. This detailed balance calculation is
on paper. Lean takes nonnegative stochastic rows, stationarity, locality
and the uphill flux identity as explicit hypotheses.

Start at zero and remove mass as soon as it leaves S. The surviving
mass at each state is bounded by w(x) at every step, since w is stationary
and the initial configuration has weight one. The invariant in BeatBarrier
forces every outgoing move from S above energy n. Thus survival through
t attempts has probability at least 1−tF, where

    F = (1/n²) Σ over directed exits x→y of z^E(y).

The outgoing edges have been counted by enumerating every configuration.
For n = 3 the numerator is 17z⁴ + 24z⁵ + 32z⁶ + 10z⁷. For n = 4 it is
82z⁵ + 144z⁶ + 168z⁷ + 78z⁸. The leading powers realise the two barriers.

| Sheet | z | Attempts with at least 99% survival |
|---|---:|---:|
| 3 by 3 | 0.1 | 45 |
| 4 by 4 | 0.1 | 163 |
| 3 by 3 | 0.01 | 521944 |
| 4 by 4 | 0.01 | 19171577 |

These are lower guarantees for a fixed size, not measured lifetimes.
A sweep would contain n² attempts. The prefactor counts possible exits
and can grow with size. The two examples establish no infinite-size
claim at fixed temperature. Gemini suggested checking boundary flux
rather than charging every high-energy configuration.

Run atlas/check-beat-thermal.sh for seven Lean results. Four existing
helpers in BeatBarrier are now public to support this proof. Run
python3 -B atlas/check_beat_thermal.py for exact enumeration of both
sheets, rational bounds and direct propagation of the surviving mass
for twenty attempts at z = 0.1.

## How many copies must a reader inspect?

For n ≥ 3, take one noiseless snapshot promised to be in S or its bitwise
complement. One query reveals one copy's binary orientation. Let D be
the least worst-case number of queries for an exact deterministic reader.
The next query may depend on every previous answer.

    2 floor(n/4) + 1 ≤ D ≤ n + [n is even].

Thus the query cost grows as the square root of the number of copies.
For 1,000 × 1,000 copies the bounds are 501 and 1,001. This says nothing
about the lifetime of a sheet that large. Access to an orientation may
itself require several microscopic measurements.

Read the diagonal. Take its majority. In a tie choose any diagonal zero
at j and diagonal one at i and return the bit in row j, column i.
To see why, suppose the intended bit is zero. Two or more diagonal errors
exclude a full line by the definition of S. Each occupied row and column
then costs at least one disagreement. Each diagonal error occupies a
distinct row and column, so at most half the votes can be wrong. In a
tie every occupied row must contain a diagonal error. Row j is therefore
empty. For the opposite bit apply the same argument to the complemented
transpose, forcing column i to be all ones.

For the converse, answer new queries with ones until floor(n/4) distinct
ones have been given, then zeros. Repeat previous answers consistently.
Through twice that many queries, fill unread sites either all zero or all
one. Both completions work because each minority site costs at most four
disagreements and there are too few to fill a line. Thus even the reader's
choice of where to look next cannot resolve the ambiguity.

Run atlas/check-beat-readout.sh for eight Lean results including both
decision-tree bounds. Run python3 -B atlas/check_beat_readout.py for
independent finite enumeration. All 21 zero-region 3 × 3 states have a
correct centre. Of the 55 zero-region 4 × 4 states, 47 have no central
errors and eight have one. By complement symmetry, any three central
sites suffice by majority. The lower bound proves these small optima
are exactly one and three respectively.

The reader does not certify region membership. Snapshot consistency
matters even when every instantaneous state is protected. On any n × n (n ≥ 4)
sheet, move a single error to each queried site by clearing it before
placing the next one. Each intermediate state is in S, yet a sequential
reader can receive an all-one transcript. This adversarial schedule
does not estimate the probability of such a path under thermal noise.

## Private random probes recover a moving bit

Keep n ≥ 4 and the same stored bit throughout. Represent each sheet by
its errors relative to that bit, so the error grid must lie in S. Allow
the grid to change arbitrarily between probes. It may depend on every
previous probe location. Choose each new site uniformly with replacement
*after* the new grid is fixed, with no advance disclosure of that site.

Under this ordering, majority voting on 19 readings has error probability
at most 611828695 / 68719476736 (about 0.89033%). The bound is independent
of sheet size. It counts probes, excluding the cost of choosing random
addresses, measuring each orientation, and maintaining the memory.

The geometry supplies the bias. A full line permits only n errors. Otherwise
the occupied rows and columns each cost at least one disagreement. If their
counts are r and c, then r+c ≤ n and at most rc ≤ n²/4 sites are wrong.
Consequently even after conditioning on the whole past, the next probe has
at most one chance in four of being wrong. Error events need not be independent.

BeatBlind.lean counts all possible site strings. The number T(t,k) of
length-t strings on four letters with at least k distinguished letters
obeys T(t+1,k) = T(t,k−1) + 3T(t,k), with k−1 truncated at zero. By
induction the fraction of probe strings with at least k errors is bounded
by T(t,k)/4^t. A static erroneous row on a 4 × 4 sheet attains equality
for every t and k. With 17 reads its majority error exceeds 1% (about
1.23848%). This is sharp for this uniform voting rule over the promised
class. Other sampling patterns can beat it on particular sizes.

The distinction from movingError is the order of observation and change.
If the current probe leaks before the sheet settles, that construction can
still fool the reader. If the memory leaves the protected region with
probability at most δ over the read window, add δ to the error bound by
replacing escaped histories with a blank error grid after first exit.
This requires the same causal ordering, without conditioning future probes
on survival. The window's duration and exit probability need separate input.

Run atlas/check-beat-blind.sh for the seven Lean results and axiom audit.
