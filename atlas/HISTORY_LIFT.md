# Can a clock lift a weight by remembering its past?

[Lean](HistoryLift.lean) · [Finite checks](check_history_lift.py) · [Reproduce](#reproduce)

The [four-contact clock](FOUR_CONTACTS.md) can acquire a rule that
reads its own recent history. A shared fresh signal can also keep the
rule in place. What use is the link to the actual past?

Connect a weight to a stream of spent observations. The entire stream
looks like independent fair coins. Yet with the clock's answer, a
reversible gate can recover a thermal bias and use it to raise the
weight. A device given the whole stream, every service opportunity and
an independent replay of the clock has exponentially small odds of
matching the lift. The distinction is which correlations cross the
input boundary.

In the specified finite model, after 100 billion encounters, starting
at height zero, the probability of **ending at or above one billion**
is

* greater than 1 − 10⁻¹⁵ using the clock's actual answers,
* at most 3(2/3)^(10⁹) for any blind device in the class below.

The stored energy comes from existing hot bits. A cold reservoir helped
prepare the bias. The delay circuit, gate, ground-state weight, clock
architecture and stream of fresh inputs are supplied. The comparison
does not show net positive work for the entire plant or the origin of
a temperature difference.

## The wiring

Keep the [clock and its acquisition experiment](FOUR_CONTACTS.md#reliability)
unchanged. For a fresh unordered pair of destinations there are 28 of
each common colour and 64 mixed. A common colour always triggers a write.
The probability of a write is 7/15, independently of the past. At a
write its colour b is a fresh fair bit. One can draw the destination
pairs in advance and pull each back through the current permutation.
This produces the original input law even though that permutation changes.

In the first probe of a write encounter take the first logical digit d
after [thermal preparation](FIVE_WIRE_RELAY.md#how-the-observations-form)
and before mixing. It has probability 1/4 of being one. The comparison
still sees the original mixed probe. After the comparison, express the
spent pair back in preparation coordinates by undoing the accepted
transposition, the XOR with the first address and the mixing flips
using the retained controls, coins and labels. This is a reversible
coordinate change on a write, where the acceptance decision is known.
Leave the outgoing pair in these coordinates.

Keep four initially independent fair delay cells p₀,…,p₃. They are
independent of the clock. On each write expose z = p₃ and set

    P′ = (d XOR b, p₀ XOR b, p₁ XOR b, p₂ XOR b).

Let c be the fifth control **before** the queue advances. Send
x = z XOR (1 XOR c) to the gate. After four writes the exposed cell is

    zᵢ₊₄ = dᵢ XOR bᵢ XOR bᵢ₊₁ XOR bᵢ₊₂ XOR bᵢ₊₃.

The installed rule gives c equal to the complement of the parity of
those four colours. Thus x recovers dᵢ. For fixed d the map
(P,b) ↦ (P′,z) is a permutation since the new head determines b.
Iteration gives a permutation on the initial cells and colour tape
for every fixed source word. Consequently the **entire exposed tape**
is uniform even conditional on the source word. No conditioning on
successful installation is used.

## A physical test of the link

Use the optional second hot bit h of the **second** coordinate of
that probe only when its repeat flag is off, with probability 13/88.
This is a previously unused bit, independent of d, with probability
2/5 of excitation. Equivalently draw both bath pairs in advance for
each coordinate and leave unused pairs untouched in the baseline.
The gate has a weight of height n between 0 and H = 10¹¹. A unit of
height equals the excitation gap. The logical bit is degenerate.
On eligible writes exchange

    (n, x=0, h=1)  ↔  (n+1, x=1, h=0)       for 0 ≤ n < H.

Fix all other states. This preserves n+h and is its own inverse.
When ineligible pass x through unchanged. Put the resulting logical
bit on the outgoing d wire. There is no action on nonwrites. The
gate never changes the upstream register, comparison or queue.

To invert, restore the old proposal and queue from the
[spent proposal label](CLOCK_DELAY.md#where-the-displaced-bit-goes).
On writes the contacts and answer function did not change. Recompute
c, undo the gate, recover z and use the new pipeline and retained
colour b to recover the old pipeline and d. Reapply the spent-pair
coordinate change in reverse before inverting the original comparison.
All random labels and spent outputs remain available to the inverse.

## The lift estimate

Allow B = 280 million encounters for acquisition. For the remaining
N = 99,720,000,000 encounters compare to ideal signed increments.
A nonservice has increment zero. A service has h minus the digit from
four writes ago, using independent dummy quarter-biased digits for
the first four writes of the suffix.

Conditioning on the write pattern alone, each subtracted digit comes
from a distinct independent preparation or dummy. The other coordinate's
repeat choices and unused hot bits are independent of these digits.
Integrating over the independent write events therefore gives independent
increments in [−1,1] with mean

    μ = (7/15)(13/88)(2/5 − 1/4) = 91/8800.

On success of the earlier installation and persistence bound, the weight
ends at least at the ideal sum minus eight. Only four boundary writes
can disagree, each by at most two. The floor helps and the ceiling
cannot prevent a rise before H encounters. The starting height of the
suffix is nonnegative. Apply Hoeffding's inequality to the unconditional
ideal sum, then take a union bound with the earlier failure event.
With t = Nμ − 10⁹ − 8 > 31 million, the new failure term is at most
exp(−t²/(2N)) < exp(−4000). Adding the installation failure below
10⁻¹⁶ gives the stated bound. This is a probability estimate, with no
long trajectory simulation.

Even allowing for disorder in the weight, its entropy in nats is at
most ln(H+1) < 26. Its free energy relative to the hot temperature
therefore increases by more than 10⁹ − 66 gap units, using inverse
temperature ln(3/2) > 0.4 in those units. This is a marginal statement
about the weight.

## Why the blind device fails

Give the comparator the write schedule, flags, all exposed z's,
all eligible h's and an independent replay drawn conditional on
schedule and flags. It can process the whole batch. It has no access
to the true colours, delay cells, unused cold inputs, mixing labels
or the other clock outputs. Independent random choices may select
a reversible device. Extra clean storage or feedback carrying
information from those excluded wires would change the comparison.

Fix the schedule, flags and independent choices. The accessible cells
are fair or hot Gibbs bits. Append a reference ladder with probability
of height j proportional to (2/3)^j, independent of those cells.
Conditioning this reference law on height zero gives the actual blind
initial law. Every energy-preserving permutation of the finite contents
and ladder preserves the reference law, since a state of energy E has
weight proportional to (2/3)^E.

The same argument works for **any measured state space** with finite
reference measure M. Write Lⱼ for the states at ladder height j and
assume M(Lⱼ) = (2/3)^j M(L₀), with M(L₀) positive. Each possible
controller must preserve M. The inverse image of Lⱼ under a fixed
controller has measure M(Lⱼ). Its intersection with L₀ has at most
that much. Therefore, even if a correlated message can choose among
R such controllers, a union bound gives

    Pr(final height ≥ k | initial height 0) ≤ min(1, 3 R (2/3)^k).

For a physical probability take measurable events and advice. The
Lean inequality also bounds the outer measure of the success set.
The argument never counts individual substrate states. In an infinite
system, preservation of this reference measure is an explicit
assumption. Invertibility alone does not guarantee it.

A blind replay has R = 1 after fixing independent choices. Even
580 million correlated bits selecting among 2^580000000 devices
give probability below 2^(−4000000) at k = 10⁹. Indeed
[2⁵⁸(2/3)¹⁰⁰]⁵ < 1/5, so the ratio to that target is at most
3(4/5)^2000000 < 1. This bounds final height, not the probability of
ever crossing a threshold.

## What would overturn the interpretation?

* Give the load direct access to d before scrambling and it can get
  the same ideal drift without a clock. The advantage depends on the
  connection to the load. The scrambling was designed for this test.
* Independently invert the correct answer with probability 1−q.
  Away from the boundaries the mean signed increment per service is
  q/2 − 7/20, positive exactly for q > 0.7. This threshold concerns
  the stated gate only.
* Equal bath temperatures remove the preparation bias. A perfectly
  symmetric initial point also remains symmetric under any deterministic
  update commuting with that symmetry. An ensemble invariant under a
  symmetry can contain individually asymmetric states. These distinctions
  matter when asking where a usable resource first appears.

## Reproduce

Run from the repository root with Python 3 and a built Mathlib checkout.

    python3 -B atlas/check_history_lift.py
    sh atlas/check-history-lift.sh /path/to/mathlib4

Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
checks 13 theorems including the arbitrary-space bound, the tape
bijection, gate and scalar inequalities. Python exhausts short tapes,
checks circuit inverses and computes the optimal blind probabilities
through 16 hot bits by matching input and target counts within each
energy shell. Any partial matching extends to a permutation of its shell.
The circuit composition with the earlier clock, probability coupling,
concentration and free energy arguments are written derivations.
AI-assisted derivation, implementation and verification.
