# One more write of delay can cost a clock its rule

[Lean](ClockDelay.lean) · [Finite calculations](check_clock_delay.py) · [Integer recurrence](check_clock_delay.cpp) · [Reproduce](#reproduce)

A population exchanges connections. It records one bit each time
it exchanges two connections with the same output. The wiring that
produced those bits also reads them. Its reading changes the evidence
on which the population will judge its next exchange.

**Moving one read by a single recorded event can separate reliable
formation from rapid loss.** At a delay of three writes the same rule
forms from every initial wiring and memory with high probability. At
four writes no rule can reliably hold. The two clocks can have exactly the same
heat transfers and **write the same bits at the same encounters**.
They differ in which parts of that history they read together.

The [previous archive](EVENT_ARCHIVE.md) gave the clock a fixed
instruction for using its history. Here the population acquires the
function that reads the history. We supply the queue and the route
back to the comparison, and ask which functions that circuit can
sustain. The queue remembers only the last eight writes.

## Which rules survive?

Call a rule protected if every proposed change of its output table
loses in the population score by at least 1/500, for every queue.
A tap reads one input position. Number those positions from zero,
starting at the newest end of the delayed window.

| Delay in writes | Protected rules | Possible common clock returns in net heat units |
|---:|---|---|
| 0 | Inverted parity and four inverted taps | 6, 21 or 31 |
| 1 | Inverted taps 0, 1 and 2 | 21 or 31 |
| 2 | Inverted taps 0 and 1 | 21 or 31 |
| 3 | Inverted tap 0 | 21 |
| 4 | None | No protected rule |

These are orders of the five-bit [register permutation](FIVE_WIRE_RELAY.md#from-a-selected-rule-to-a-period).
Individual orbits can be shorter. Losing a particular rule need not
destroy every rhythm.

* For delays zero through three, from **any** start, a protected
  rule is in place after 22 million encounters and persists for the
  next billion, with failure below **10⁻¹⁵**. The estimate includes
  turnover of every connection in every 1,024-encounter window
  inside that billion, and at least 31 net heat units per encounter.
* At delay four, from **any** start, the probability of keeping
  the current output table without interruption over 231,000
  encounters is below **10⁻²⁰**. This permits later returns.
* At zero delay, start with F reading input bit zero without
  inversion. For every initial queue, at encounter 500 the probability
  of an inverted tap exceeds 1.8% and that of inverted parity
  exceeds 5.5%. These are separate lower bounds from the same start.

These durations are conservative certificates. They do not estimate
typical acquisition or loss times. They follow from finite calculations
and probability bounds, with no billion-encounter simulation.

## What the population writes

As in the [self-wired clock](SELF_WIRED_CLOCK.md), a wiring π permutes
16 addresses and F is the first output bit of π. Every F stays balanced
since changing π by a transposition preserves bijectivity. At each
encounter choose a fresh uniform unordered pair of distinct addresses.
The two endpoints propose to exchange destinations.

Let x₀ be the newest recorded bit and x₇ the oldest. At delay d the five
controls for preparing that encounter's observations are

    x₀, x₁, x₂, x₃, F(x_d, x_(d+1), x_(d+2), x_(d+3)).

The first argument of F occupies the low bit of its address. The
fresh four-bit control input of the previous clock is gone. No
controller checks whether a target rule or a given period has appeared.

Keep the [original thermal preparation and comparison](FIVE_WIRE_RELAY.md#what-each-device-does).
Each of 32 million independent probes chooses a control uniformly
with replacement. Zero selects collision weight 125, one selects
2500. If the proposed wiring agrees on at least as many observed
pairs as the old wiring, exchange destinations and apply the same
transposition to both addresses of every spent pair. Use the old F
for the register steps during preparation. Retain all random labels,
spent probes and bath outputs.

On an exchange of two destinations with the same first bit, **write
that bit**. Such a proposal always ties and is accepted. The wiring
changes, F holds and the queue advances. On an unlike proposal the
queue holds whether the exchange is accepted or rejected. Hence an
individual encounter can either write or change the rule, never both.

### Where the displaced bit goes

Use the *updated* wiring to express the retained proposal as an
unordered pair of output addresses. This is a bijection on the 120
possible proposals, since the wiring is a permutation. An accepted
exchange reverses the two endpoints but preserves their unordered
image. The common colour, when it exists, is unchanged.

There are 28 pairs of each common colour and 64 unlike pairs. For
a common colour, keep the two distinct three-bit suffixes, insert
the colour at the head of the queue, and replace the first bit of
both output addresses with the ejected oldest bit. Convert back
through the updated wiring. The resulting spent label can take the
same 120 values as the input label. Unlike pairs pass through.

In reverse, the updated wiring decodes this label. Its common colour
restores the tail of the old queue, and the new head restores the
original colour of the pair. Only then undo the comparison and
preparation with the restored proposal and queue. The full circuit
is reversible. The proposal wire never has to start blank. Its
spent value must remain available to the inverse.

### Why delay selects a rule

Write j for the number of ones on the five controls. From the
[score inequalities](FIVE_WIRE_RELAY.md#why-the-two-histories-separate),
parity can escape at j = 0 and a tap at j = 5. All other control
counts decisively reject changes to the corresponding rule.

An inverted tap at position i supplies the complement of x_(d+i).
It prevents five ones precisely when d+i < 4. The inverted parity
rule prevents five zeros only at delay zero. With positive delay,
put a single one in the oldest place of the delayed window and zero
everywhere else. The recent window is empty of ones and the parity
output is zero. The [enumeration](check_clock_delay.py) separately
checks all other balanced functions for escape, including nonlinear
ones.

At delay three, the one protected tap cancels the fourth bit in the
count. Its own answer is the complement of that bit, so

    j = 1 + x₀ + x₁ + x₂.

This gives an order test. Exchange the same pair of colour zero
three times and a disjoint pair of colour one once. With the
protected wiring, putting the one first produces j = 1 and putting
it last gives j = 2. The final wiring, number of swaps and heat
transfers can be identical. Only the order of the events differs.
The probability that the next probe uses the larger mixing weight
changes from 1/5 to 2/5. Both values still protect the rule.

## Why the rule actually forms

For a fixed delay it suffices to keep F and the newest 4+d bits w.
Older bits only go out on spent wires. No independence between w and
F is assumed. At delay three this gives 12,870 × 128 = 1,647,360
states. The finite calculation keeps their positions distinct.

In an auxiliary process force acceptance for population score
gains at least 1/500, force rejection for losses at least 1/500,
and allow either action otherwise. The score is the mean product
of output signs on the two addresses of a probe. The [exact score
calculation](check_five_wire_relay.py) averages over all displacements
and addresses and checks the Walsh expression independently. The
six possible values of j choose six tables of scores.

Start the integer value V₀ at 30,000,000 on the chosen target and
zero elsewhere. For each of the 64 unlike proposals, take the old
value at the accepted successor, at the unchanged state, or the
smaller of those two, according to the forced or open decision.
Call their sum U. If w·b inserts the newest bit b and drops the oldest,

    V_(t+1)(F,w) = floor((28 V_t(F,w·0) + 28 V_t(F,w·1) + U) / 120).

Conditional on any full past, exactly 28 fresh proposals write zero
and 28 write one. This holds whatever the hidden permutation within
the colour classes. Thus each step bounds the expected continuation
from below even for a decision that uses more than the displayed
state. Induction and rounding down give a lower bound on the target
probability after division by the scale. The largest numerator is
3,600,000,000, within unsigned 32-bit arithmetic.

| Delay | Minimum V₅₀₀ for any protected rule over every start |
|---:|---:|
| 0 | 1,761,943 |
| 1 | 324,014 |
| 2 | 157,044 |
| 3 | 27,693 |

Each is above 1/1,100 of the scale. With delay zero and the fixed
initial bit-zero rule the separate minima for taps and parity are
561,220 and 1,668,927. The integer calculation retains the exact
target counts and checks selected two-step values against a second
implementation that expands all 120 proposals directly.

All protected targets are absorbing in the auxiliary process.
Conditioning successively on 44,000 blocks of 500 encounters bounds
the chance of missing them by (1099/1100)⁴⁴⁰⁰⁰ < (3/8)⁴⁰. The same
[conditional comparison estimate](FIVE_WIRE_RELAY.md#3-couple-back-to-the-physical-update)
applies before each fresh batch. The error bound for a decisive
vote or a truncated collision tape is

    ε = 2⁻⁹⁰ + 32,000,000 · 2⁻¹²⁸.

Both processes use identical labels until the first disagreement.
For H = 10⁹, adding the heat and turnover errors gives

    (3/8)^40 + (22,000,000 + H) ε + H/2^96 + 16H (113/120)^1024
      < 10⁻¹⁵.

No independence between staying installed and writing a particular
history enters this argument.

## Why the fourth write matters

Fix the current rule and consider a copy that holds that rule
through the next 20 encounters. Couple it to the real machine until
the first change of F. Given any past, the next write symbol is
zero, one or absent with probabilities 28/120, 28/120 and 64/120.
These three conditional probabilities are constant. Hence the
sequence of these outcomes is independent over encounters, even
though the overlapping windows are dependent.

The probability of at least eight writes in 20 trials exceeds 3/4
by the binomial sum with success probability 7/15. Conditional on
any such set of write times, the frozen queue is then exactly
uniform, regardless of its initial state. On the next encounter,
average over that uniform queue and the fresh proposal. For every
unprotected F, the minimum probability of a decisively improving
move is 1/80 at delay zero and 1/160 at each positive delay. The
audit enumerates these minima over the entire tables.

If the frozen copy encounters this opportunity on step 21, either
the real rule has already changed or the machines still agree and
the real machine will change except for a possible comparison error.
This comparison uses the unconditional frozen experiment. Conditioning
the queue on having survived 20 encounters would bias the calculation.

At delay four every rule is exposed. Starting with any history, the
chance of surviving 21 further encounters unchanged is at most
1 − (3/4)(1/160) + ε < 219/220. Iterate over 11,000 such blocks
to get (219/220)¹¹⁰⁰⁰ < (3/8)⁵⁰ < 10⁻²⁰. This also applies
immediately after changing the delay on an already installed clock.

## Two controls and the physical limits

### Identical records, different delay

Start two copies with the same eight bits and the rule protected
at delay three. Leave the first copy at three and set the second
to four. They can be taken at any point after acquisition. Over the
next 231,000 encounters, the first keeps the rule and the second
changes it at least once, with joint failure below **10⁻²¹**.

For each encounter draw one uniform unordered pair of distinct
**output** addresses. In each copy pull it back through that copy's
old wiring. A permutation maps uniform pairs to uniform pairs, so
both copies still receive the correct conditional proposal law.
Their physical input pairs may differ. In either copy the output
pair survives the comparison as an unordered set. Its two colours
therefore force the same write or hold and the same recorded bit.
Induction gives identical queues at every encounter, even if the
rules later disagree. Lean checks this pathwise identity in
`identical_record`. It holds for arbitrary decision sequences.

The protected clock can lose the rule only on a comparison or
truncation error. Add its 231,000 ε bound to (3/8)⁵⁰ for the delayed
clock. No independence between copies is required.

**Heat.** Couple the runs with the same bath
states, repetition choices and initial logical bits for preparation.
The displacement mixing occurs after the thermal exchanges and
only touches degenerate wires. Heat transfers are equal path by
path. The order correlations of the control bits can differ. A
delay is measured in completed writes, which need not be equally
spaced in encounters.

**Equal bath temperatures.** Give the two bath bits identical
excitation probabilities. The exchange of (1,1,0) and (0,0,1) now
preserves the product law with a fair logical bit, including on a
repeat with fresh baths. The displacement remains uniform through
the mixing. The two addresses of each probe are then independent
uniform words. For a fixed proposal, applying its transposition to
both words exchanges the two scores without changing their joint
law. Ties favour acceptance, so each unlike proposal is accepted with
probability at least half. The conditional chance of no change is
at most 1 − (64/120)/2 = 11/15. Over 200 encounters the chance of
uninterrupted retention is below 10⁻²⁶ at *every* delay.

The written colours themselves are fair under both thermal settings.
What arises under the gradient is a persistent way of **using** them.
The comparison circuit, shift queue, fresh proposals, baths and event
order are supplied. The model establishes neither the origin of that
apparatus nor an absolute clock, an erasure cost or a law of biological
growth. Storage and switching work are outside the heat ledger.

## Reproduce

From the repository root, use Python 3.10+, a C++17 compiler named
`c++`, and a built Lean 4.36.0 project with
[Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

    python3 -B atlas/check_clock_delay.py
    sh atlas/check-clock-delay.sh /path/to/mathlib4

For the underlying thermal score and register calculation also run
`python3 -B atlas/check_five_wire_relay.py`. The delay checker builds
its single-threaded integer calculation in a temporary directory.

Lean checks 27 theorems covering the abstract reversible writer,
composition and inverse, shared records, overlap tests, the order witness, the local
recurrence inequality and numerical implications. Python checks the
finite label exchange, score tables and escape counts. C++ evaluates
the large recurrence. The probabilistic coupling and interpretation
are arguments on paper. This is an AI-assisted construction with no
claim of priority or empirical validation.
