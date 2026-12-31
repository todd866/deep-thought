# What changes between ticks?

[Lean proofs](GrowingClock.lean) · [Numerical and exact checks](check_growing_clock.py) · [Reproduce](#reproduce)

A clock is silent. The relative phases of three oscillations change
twice. When the clock next ticks, **the order of those two changes
decides which bit gets written**. Every squared amplitude stays constant
at all three discrete stages.

We call this change between registrations *metatime*. The distinction
is operational. An internal sequence can have an order even when the
record assigns it no elapsed time. The example works with just three
modes. It also works in infinitely many independent blocks with finite
total squared amplitude.

One reversible trajectory can also revisit **every finite wiring** of
a fixed countable set of sites while showing a clock the same wiring
at every tick. [How the connections change](#can-one-trajectory-explore-every-connection)

A separate construction asks where a working clock can come from.
There the machine begins with **zero active cells**. A heat source
and a shared history let it attach cells that help it attach more.
Replacing that history with an independent copy leaves the same
source running and keeps the mean installed length below two in
stationarity.

## Two turns, one write

Take three labelled oscillators of equal amplitude, in phase or in
antiphase. Write their signed amplitudes as a vector. Let A and B be
quarter-turns in two different coordinate planes.

    A(x,y,z) = (−y,x,z)        B(x,y,z) = (x,−z,y)

For the equal magnitudes used here, each coordinate keeps its squared
amplitude. The geometry we read is the three pairwise products
(xy, yz, xz), with fixed channel labels. These are the off-diagonal
entries of a Gram matrix. They distinguish relative phases.

| Hidden route | Start | After first turn | After second turn | Write to a blank bit |
|---|---|---|---|---|
| A then B | + + + | − + + | − − + | 1 |
| B then A | + + + | + − + | + + + | 0 |

The register stays fixed through both turns. At the mark, XOR its
old bit with the sign bit of xz. Both turns change the Gram data on
each route. The second route even returns to its starting point.
Swapping the order changes the next write for **either** old bit.

The route is an internal control that remains present. A single
three-stage permutation carries out the two turns and the write.
To undo it, undo the XOR, then the second turn, then the first, using
the retained control. This gives a concrete example of an internal
change with a later observable consequence. The order matters even
when the number of internal changes is identical.

Block j, starting at zero, can have amplitude 2^(−j−1) on each of its
three modes. The total squared amplitude is then 3 Σ 4^(−j−1) = 1.
The signed states are a subset of a real infinite-dimensional Hilbert
space. The Lean model works on the sign sequences. The embedding and
norm calculation are the interpretation given here.

Let c select the routes independently, with 1 for A first. At the
first mark, the record b becomes b XOR c, coordinate by coordinate.
For a fixed old record and fixed initial mode signs, every proposed
new record occurs for some c. Thus even k observed output bits admit
all 2^k continuations. The choice was present in the hidden controls.
There is no production of information from nothing. Three modes
already suffice for the single-bit effect. Infinite parallel operation
is a mathematical idealisation.

## Can one trajectory explore every connection?

Fix labelled inlets and outlets. A wiring is a bijection between them.
We can place the sites in three dimensions, but the proof uses only
the labels and the ability to reassign connections. A deformation
of intact strands fixing their endpoints preserves their pairing.
Reconnection, a switch, or an effective interaction is extra physics.
These sites are not mathematical singularities of a field equation.

Three different assertions are easy to confuse.

1. Varying hidden controls can lead to any next record. The turns
   above give this for a family of initial states.
2. One initial state can visit every finite wiring over and over.
   This needs a dynamical law. We give one below.
3. One discrete orbit can visit every infinite wiring. This fails.
   Already on disjoint pairs, swap or leave each pair independently.
   For any list of binary patterns, flip entry j of pattern j to
   obtain a pattern missing from the list. Equivalently for a list
   of arbitrary wirings, set the decision on pair j to disagree with
   the listed wiring on its first inlet.

For n sites on either side, choose a ranking of the n! possible
permutations. Advance the rank modulo n!. This is reversible and
visits every wiring exactly once per cycle. A recorder sampling once
per cycle sees the same wiring forever. With three sites there are
six wirings between returns, counting the opening state. A reversible
device that just exchanges two outputs repeatedly visits only two.
The ability to undo a move supplies no coverage guarantee.

### One fixed countable set of sites

Start from **any** wiring W of the natural numbers. Choose a list
P₁, P₂, … containing all permutations of finite initial segments,
extended by the identity elsewhere. To get Pₖ, unpair k−1 into
(n,r) using the standard natural-number pairing function and decode
rank r modulo n!. This list is onto since each finite rank has a
pairing code. Repetitions are harmless.

Use an internal integer phase m. Set D(0) to identity. For m nonzero
let k be the number of times |m| can be divided by two before it is
odd. Use identity when k = 0 and Pₖ otherwise. The fixed update is

    (m, V) ↦ (m+1, D(m+1) D(m)⁻¹ V).

The inverse decrements the phase and reverses the two factors. Starting
at (0,W), the wiring at m is D(m)W by cancellation. Consequently

* **Every odd phase shows exactly W.** A clock ticking there cannot
  distinguish the process from permanently frozen connections.
* At phases 2^k (2j+1) the wiring is Pₖ W. Each prescribed finite
  rearrangement has a return gap bounded by 2^(k+1) internal steps.
  The bound depends on the chosen rearrangement and ranking.
* For any finite list of distinct inlets and distinct desired outputs,
  map the current W-images to the targets. Take an initial segment
  containing the two finite sets and biject the unused elements of
  the domain onto the unused elements of the range. This completes
  the request to a finite permutation in the list.

Thus the orbit meets every nonempty set specified by finitely many
connections. In the topology of pointwise convergence on permutations
this means the orbit is dense. Every state visited still agrees with
W outside a finite set. Density and exhaustive visitation are different.

These visits take place **across** many tick intervals. In the countable
construction there is one even phase between consecutive odd marks.
One gap cannot contain infinitely many discrete visits in a finite
number of steps. The schedule, unbounded phase and decoder are given.
No spontaneous search, locality, efficient implementation or physical
preference for the prime two follows. We use two to hide every excursion
from a clock that looks at every other phase.

## Which clock measures the change?

A world-state description V is recoverable from a clock reading T
exactly when V agrees at all points sharing each attained value of T.
In the example the public record can stay constant while the phase
geometry fails that test. A repeating pointer can also revisit the same
reading in different circumstances. A record of past ticks can carry
distinctions the pointer loses.

Even the number of intervening moves cannot be inferred in general.
Take any reversible encounter map F on full states x. Assign each x
an arbitrary nonnegative integer w(x). Replace the link to F(x) by

    (x,0) → (x,1) → … → (x,w(x)) → (F(x),0).

Fix unused labels above w(x). The predecessor of (x,0) is
(F⁻¹x,w(F⁻¹x)). The first return to a mark is always F(x).
The entire sequence at marks is unchanged. This separate construction
isolates the ambiguity in duration. The two turns above demonstrate
genuine internal change.

There is a statistical consequence. On a finite cycle, counting marks
weights each position equally. Counting internal positions uniformly
and reporting the last mark weights x in proportion to 1+w(x). Any
strictly positive rational distribution on that cycle is possible.
For a four-mark cycle labelled 0,1,2,3, a pointer reading only parity
shows even at 0 and 2. Given even, the chance of mark 0 is 1/2 under
mark counting and 99/100 under internal counting with lengths 99 and 1
at those two marks. Reporting the *last* mark already chooses a direction.

The configuration graph can be described all at once. Along its links
the configuration changes. Successor, encounter type and readout are
supplied. No preferred duration, physical spacetime, fundamental
arrow or conscious experience follows from the graph. In particular,
a rate per encounter below makes no prediction in seconds.

## Can a clock build up its own memory?

[Shared timing](SHARED_TIMING.md) supplied the whole memory bank at
the start. Here each new attachment costs one energy gap. Its first
reading is useless. Later it can exploit a correlation with the other
cells. A reverse move can detach it.

For k ≥ 28 give the device C = 1000k slots, with exposure parameter
κ = 1/(8000k) per active cell. Let M = 200k, B = 50k and H = 4^k.
Start empty. Count encounters with fresh inputs, including failures.

* The expected number of encounters to reach M active cells is at
  most 200M.
* Starting at that first hit, the bottom B cells stay attached for
  H encounters and the first k wheels complete at least one net turn
  of their joint orbit, except with probability at most
  H(60/61)^(M−B) + 4,000,000/H.
* With independent replay, the chance of reaching M by encounter t
  is at most (t+1)(2/3)^M.

For k = 32 the mean assembly bound is 1,280,000 encounters to install
6,400 cells. The replay chance by that deadline is below 10^(−1100).
The post-assembly failure bound is below 2.2 × 10^(−13) over 2^64
further encounters, protecting 1,600 cells. This very long window
allows a period of at least 2^32 signed motor steps. Assembly time
is an expectation. The window starts on arrival.

The cells, control logic, thermal inputs and a supply of random spare
states are given. The argument accounts for attachment energy and a
competing loss channel. It does not price fabrication, preparation
of the baths, routing, or operating every gate in real hardware.
The number of elementary operations per encounter can grow with length.
At fixed positive κ, increasing capacity alone leaves typical length
bounded.

## One reversible encounter

The state has an active prefix of length n and energy n in equal gap
units. Each slot holds an orientation a, a pair W of colour bits, a
masked digit P and a wheel y in {0,…,5}. All are energy-degenerate
and initially independent uniform. Take a₀ = 0 as the anchor. Number
slots from one. A wheel has radix three if its orientation matches
its predecessor, two otherwise. Its digit is y modulo that radix.
Keep the quotient.

Prepare a digit d by the [two-bath exchange](FIVE_WIRE_RELAY.md#how-the-observations-form).
Start fair. An independent hot bit and cold bit are one with probabilities
2/5 and 1/15. Swap triples 110 and 001 in digit, hot, cold order.
Repeat with fresh bath bits with probability 75/88. Retain the label
and all outgoing bits. One contact sends a probability q to 1/25 + 44q/75.
The mixture gives P(d=1) = 1/4 and mean transfer of a quarter gap from
hot to cold. The attachment gate uses its own independent hot bit h.

1. Take two independent fresh uniform two-bit pairs. Flip lane 1 of
   the first pair by the parity of the lowest active wheel digit
   (zero if empty). Call the result b. Store b on the shared route or
   the other pair on replay. Call the stored pair r. The unused pair
   leaves. This feedback preserves conditional uniformity.
2. At positive length expose the signal

       x = Pₙ XOR W₁[aₙ₋₁] XOR (XOR over 1 ≤ i < n of Wₙ₋ᵢ₊₁[aᵢ]).

   Shift W by one, inserting r at the base, and keep the last pair
   as output. In parallel set P′₁ = d XOR b[a₁] and
   P′ⱼ = Pⱼ₋₁ XOR b[aⱼ] through the old length. At zero length
   use x = d XOR b[0] and pass both pairs out.
3. If n < C, exchange the first dormant slot with a fresh independent
   uniform slot, retaining the outgoing slot. Neither the gate nor
   its choice of route inspects this replacement.
4. Use edge e = n+h. Outside 1,…,C hold. Otherwise a retained fresh
   uniform label selects maintenance with probability
   rₑ = κe/(1+κe). For rational inputs a common finite partition
   suffices. Maintenance exchanges (e−1,1) and (e,0) in (n,h), leaves
   x unchanged and does not turn the wheels. Otherwise the motor swaps
   (e−1,1,0) and (e,0,1) in (n,h,x), fixing other states.
5. On a motor swap turn the common lower e−1 wheels by one mixed-radix
   step, positive for attachment and negative for detachment. Position
   one is least significant. A departing cell remains in its slot
   until exchanged. Keep the outgoing h and x.

The same edge e and label specify the inverse gate. Energy n+h is
unchanged. Undo the motor turn on the common prefix, the spare
exchange, the colour shift and the masks in reverse. The emitted pair
restores the old tip colour and x restores the old tip digit.
The old phase is now available to undo the input flip. Reverse the
bath exchanges last. This inverse requires the retained outputs.

The old phase can affect future growth for identical external packets.
At length one set a₁ = 1, P₁ = W₁ = 0, raw pair zero, d = 0 and h = 0
with the motor selected. Length holds. On the shared route the next
signal equals the old phase bit. A motor encounter with h = 1 then
attaches exactly for phase zero.

The two constructions compose. Apply the two hidden turns before an
encounter and XOR the resulting sign of xz into raw lane 1 as well.
This lets route order change attachment in the same example. The
additional flip is invertible given the retained geometry. Since the
raw pair is fresh and uniform, the growth law below is unchanged.
A difference under identical packets need not produce a difference
in their ensemble averages.

## What the motor sees

At the start of encounter t, call a nonempty tip fresh if the previous
move was an attachment, mature otherwise. A fresh tip has an untouched
uniform P independent even of its new W and orientation. For a mature
tip the following holds for every j ≤ n. For a fresh tip it holds for
j < n.

    Wⱼ(t) = r(t−j)
    Pⱼ(t) = d(t−j) XOR (XOR over i=1,…,j of b(t−j+i−1)[aᵢ]).

Indeed, the base is overwritten at every active shift. Each later
position takes the preceding digit and one new lane. At the old tip
the old digit exits as x and never propagates to a newly attached
cell. A push therefore creates just one exception, the new tip.
A hold or pop removes the exception. Surviving orientations stay fixed.

For shared history, substitution cancels all lanes at a mature tip
except the last comparison. When aₙ = aₙ₋₁ the result is d(t−n).
Otherwise it is that digit XOR the difference between the two lanes
of b(t−1). On replay the newest stored colour is independent.

Condition on the reduced history of lengths, active orientations, motor
signals, routes and wheels. Do not condition on the unexposed tapes,
spare internals or spent preparation outputs. The corrected pairs
are fresh uniform given the entire past before their respective draws.
The previous move at positive length used the old colours, so it did
not inspect the newest pair. A root departure gives a fresh tip.
The exposed preparation index t−n increases by zero, one or two on
push, hold or pop respectively. A repeated index occurs only on entry
to a fresh tip, where the signal is independently masked. Thus a mature
digit has not previously been tested. At zero length the root uses a
fresh digit and a fair mask. This justifies conditional rates at each
encounter, without assuming independence of successive lengths.

At a mature matched tip the n selected colour bits and the masked digit
have an (n+1)-way correlation. For the pre-read history, condition also
on the differences of the two lanes in each contributing pair.
Each pair retains a common independent fair bit. Past mismatch tests
used only the differences, and fresh tip tests were masked by independent
digits that exited immediately. Root packets do not survive into the
shift. The n selected bits are therefore jointly uniform. Their parity
XOR the masked digit has probability 1/4 of being one. Each proper
marginal is uniform. The full relationship powers the advantage.

## Reaching a target

On an edge of maintenance probability r, the up and down probabilities
for a fair signal are α(r) and β(r). For a mature matching tip they
are u(r) and d(r).

    α = (1+r)/5       β = 3(1+r)/10
    u = (3+r)/10      d = (3+9r)/20

Use the probabilities at the upper edge n+1 for up and at n for down.
Suppress motion outside the walls. With a mismatched tip or replay,
use the fair rates. A fresh tip always begins fair. Each new link
independently matches with probability one half at arrival, since the
replacement orientation is fresh even conditional on the parent.

For a fixed type i (match or mismatch) at level n let Uᵢ and Dᵢ be
its mature up and down probabilities. Define

    Rᵢ = Uᵢ/Dᵢ
    mᵢ(n) = α(rₙ₊₁) + (1−β(rₙ)) Rᵢ
    ℓᵢ(n) = 1 + (1−β(rₙ))/Dᵢ.

Set upper probabilities to zero at capacity. These are a ratio,
the expected number of direct pushes from this cell before removal,
and the expected local visits including the first visit. Indeed, after
the fresh encounter the cell survives with probability 1−β. Whenever
a child returns, the parent is mature. In this finite reduced chain a
child eventually returns with probability one, since a string of down
moves has uniformly positive probability. Counting only mature visits
gives a geometric mean count 1/Dᵢ conditional on surviving the first
encounter. This also gives the formula for mᵢ.

Let sₙ be the probability that a new level n reaches M before its own
removal, averaged over the fresh orientation. Set s(M) = 1. For n < M
write s = sₙ₊₁. A mature cell succeeds through a child with probability
Uᵢ s per visit and dies with probability Dᵢ. All other paths return
to the mature case. Its success probability is Rᵢ s/(1+Rᵢ s). The
fresh encounter then gives

    α s + (1−β−α s) Rᵢ s/(1+Rᵢ s) = s mᵢ(n)/(1+Rᵢ s).

Average this over the two types. Up to M the edge probabilities are
at most 1/41. Hence the matching ratio is at least 37/20 and the
mismatch ratio at least 2/3. Also α ≥ 1/5 and 1−β ≥ 69/100.
For s ≥ 1/40 the fresh probabilities are at least 7/200 and 2/125
respectively. Their average exceeds 1/40. Backward induction gives
sₙ ≥ 1/40 throughout, and every mature success probability is ≥ 1/61.

Stop on reaching M or after t encounters, whichever comes first.
Before seeing the new orientation, each push has probability at least
1/40 of surviving to the eventual first hit of M. At most M of these
pushes can survive, even if the hit occurs after t. Summing conditional
expectations bounds expected pushes by 40M. Each pre-hit encounter
has up probability at least 1/5. Letting t increase gives the 200M
bound on expected assembly.

## Retention, clock progress and the control

A drop below B after the first hit must start with some M to M−1
crossing. It must then remove every mature top from M−1 through B
before returning to M. At each level the conditional removal chance
is at most 60/61. A union bound over H possible starts gives
H(60/61)^(M−B).

Let J count maintenance detachments minus maintenance attachments.
The signed motor count equals the length change plus J. At n ≥ B,
the expected increment of J is at least

    (3/5) rₙ − (2/5) rₙ₊₁ ≥ 1/1000

since rₙ ≥ 1/161 and adjacent gaps are at most 1/8000. The cap can
only improve this bound. After a drop below B, replace future increments
by the constant 1/1000 for the estimate. The centred martingale
increments have conditional variance at most one. Orthogonality and
Chebyshev bound the chance that the modified sum falls below H/2000
by 4,000,000/H. On the retained event the sum was unmodified. The
length change is at least −M, so the net motor count is at least
H/2000−M ≥ 3^k for k ≥ 28, outside the two exceptional events.

Each of the first k digits has remained active. Their joint position
tracks the signed motor count modulo the product of their radices,
between 2^k and 3^k. This is an orbit in signed steps. Individual
steps can run backwards. A circulating pointer by itself cannot
date its previous visits.

On replay, α(r) = (2/3) β(r) on each edge. The length chain therefore
has stationary weights proportional to (2/3)^n and zero signed motor
current by the same edge balance on the motor channel alone. Starting
from zero, the probability of length M at any fixed encounter is at most
(2/3)^M by detailed balance for the corresponding power of the kernel.
Sum over t+1 observations to obtain the control bound.

## Long-run size and price

In the finite reduced chain, weight the root by 1/α(r₁).
For each nonempty word of link types i₁,…,iₙ assign fresh weight

    v = 2^(−n) ∏ over j < n, j ≥ 1 of mᵢⱼ(j)

and mature weight v(1−β(rₙ))/Dᵢₙ. The fresh weight is half the total
push flux of the parent. The down flux is vβ + v(1−β) = v. Hence every
push to a child has equal total return flux. Adding these returns to
the fresh and mature holds gives the claimed mature mass, including
at the cap. This proves balance before normalisation. The root is
accessible from every word, and pushes and holds reach every age and
word, giving uniqueness for this reduced chain.

Summing over words gives level weight ℓ̄(n) times the product of m̄(j)
for 1 ≤ j < n, with bars denoting fair averages over the two link
types. At fixed κ the latter factors tend to 2/3 far from the base
and ℓ̄ stays bounded, so increasing the cap alone cannot give unbounded
typical size.

For the family above κC = 1/8. Replace both adjacent edge arguments
in m̄ by r = κn/(1+κn), obtaining μ(r). The error is uniformly O(κ)
since all denominators stay bounded away from zero. Directly,

    30(1+3r)(μ(r)−1) = 4−50r+6r².

Putting y = κn makes the sign that of 4−42y−40y². Thus the rescaled
stationary length concentrates at y* = (√601−21)/40 ≈ 0.08788.
Indeed κ times the log of the unnormalised level weight converges
uniformly to the integral of log μ(x/(1+x)) from zero to y, by
Riemann sums. The root and the factor ℓ̄ contribute vanishing terms.
The integral has a unique strict maximum at y*. Outside any fixed
neighbourhood there is a fixed gap, which dominates the O(1/κ)
number of levels exponentially. In stationarity the mean length
change vanishes. Taking the expectation of the maintenance difference,
the signed motor rate tends to y*/(5(1+y*)) ≈ 0.01616 per encounter.

## Reproduce

Use Python 3.10+ and a built Mathlib project.

    python3 -B atlas/check_growing_clock.py
    sh atlas/check-growing-clock.sh /path/to/mathlib4

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The 47 Lean theorems cover the attachment gate, scalar bounds, the
reversible refinements, readout criterion, hidden turns, countable
sign model, finite sweeps, recurring finite permutations, constant
sampled wiring and binary diagonal argument. The finite partial
extension, Hilbert interpretation, full machine inverse, conditional
history law and probabilistic arguments are written proofs.

The Python audit checks 20,000 sampled round trips, both feedback
examples, 126 wheel words, 625 time refinements and 5,970 exact
stationary balances. It propagates the full occupied colour and digit
states from empty for eight encounters at C = 2 and κ = 1/4 for
both routes. Conditional uniformity permits integrating out wheels
and unused spares. It also checks the k = 32 bounds by rational
arithmetic. AI-assisted derivation and verification. No empirical
claim or priority claim.
