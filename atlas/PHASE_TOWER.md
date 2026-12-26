# A binary record with infinitely many independent clock phases

The same stationary binary stream can have all four properties below.

* Every three-bit probability agrees with a uniformly phased repetition
  of 01111. No run of ones exceeds five.
* A bounded clip suffices for message framing and playback orientation.
* The whole record has a factor rotating on a countably infinite product
  of circles, with independent uniform phases and no collective period.
* The remaining payload rate can be made arbitrarily close to the
  [fixed-count limit](LOCK_CAPACITY.md) of 0.3704571988 bits per tick.

The countable family of detectors has **no common finite reading horizon**.
A factor means a measurable function of the record whose evolution follows
the specified rotation. It does not mean a finite clip determines a real
angle exactly.

## From bounded discrepancy to a circle

For a binary event E visible in the record let Sₙ be nα minus its count
in the next n ticks. Suppose Sₙ stays bounded almost surely. As in the
[rational argument](LOCK_DISCREPANCY.md), let A be the infimum of the
eventual upper bounds of Sₙ. This is the finite limsup and is measurable
by testing rational bounds. With T the time shift,

    A(x) = α − E(x) + A(Tx).

Thus −A modulo one advances by α. For countably many events this holds
simultaneously on a common full-measure set. If 1 and the rates are
rationally independent, the joint phase law is uniform product measure.
Indeed stationarity multiplies every nonconstant finite Fourier coefficient
by a phase different from one, so it vanishes. This identifies each finite
marginal by density of trigonometric polynomials.

## Put all the events into one stream

Use the [fixed frame](LOCK_FRAME.md) with chunk size n ≥ 2, h ≥ 3 chunks
and bit length L. Reserve the first two chunk ranks for a tag and an
event bit. All remaining ranks carry independent uniform payloads.

Index frames by a counter j increasing by one. Level i consists of indices
congruent to 2ⁱ modulo 2^(i+1). The tag is the parity of the level.
For a stationary version choose compatible uniform residues modulo all
powers of two by an infinite string of fair bits (a Haar 2-adic origin).
Almost surely no integer translate has every residue zero. Choose the
origin within a frame uniformly.

To recognise level i at the current frame, inspect the four tags at
offsets 2ⁱ times 1, 3, 5 and 7. **They differ exactly at level i.**
At a lower level adding these offsets leaves the level unchanged. At a
higher level all four become level i. At level i divide the index by 2ⁱ.
Adding the four odd numbers to this odd quotient gives all even residues
modulo eight. In particular 2 and 4 occur, giving opposite tag parities.
This is local for each i and requires no absolute frame index.

For the ith odd prime pᵢ choose αᵢ = fractional part of log₂ pᵢ. At a
level-i frame advance its circle by αᵢ and put the wrap bit in the event
chunk. Other circles stay put. Use independent uniform initial angles.
This update preserves the product law and is invertible given the counter.
The two-sided payload shift and within-frame phase complete a reversible
stationary realisation. The tags and wrap bits are encoded as ordinary
payload ranks, so neither alters the triple counts or frame markers.

At bit resolution let Eᵢ fire at a frame start precisely when level i
is selected and its wrap bit is one. This is a finite record test using
the marker and the four future tags. Its selected starts are spaced by
dᵢ = L 2^(i+1). In N ticks the visit count k differs from N/dᵢ by at
most one. From starting angle x the wrap count is

    floor(x+kαᵢ) − floor(x).

It differs from Nαᵢ/dᵢ by less than two, uniformly in N and i. Apply
the circle result to rates αᵢ/dᵢ. Clearing denominators in any finite
integer relation with 1 would equate a product of odd prime powers to
a power of two. Unique factorisation forces every coefficient to vanish.
The recovered phases rotate at every bit tick even though the encoder
updates just one selected circle per frame.

With h=n growing, two reserved chunks cost a vanishing fraction of capacity.
The 65-bit working example uses n=2 and h=3, leaving one ternary payload
symbol. [Code](phase_tower.py) generates finite positive-index prefixes at
zero initial angles using integer powers to obtain exact wrap counts.
This example tests the encoding, not the stationary distribution.

The prime frequencies and dyadic addressing are supplied by design.
Other rationally independent rates also work. The result shows how
infinite-dimensional phase organisation can be present behind simple
local statistics. It does not derive the physical selection of primes.

[Lean](PhaseTower.lean) checks the real eventual-bound argument, phase
identity, discrepancy estimate and odd-residue witnesses. [Audit](check-phase-tower.sh).
[Tests](test_phase_tower.py) check twelve address levels, seven decoded
prime channels in both directions and exact count bounds. The stationary
construction, Fourier argument and limiting payload claim are on paper.

[Counting finite records](TOWER_COUNT.md) gives the exact growth law after fixing every payload symbol.
