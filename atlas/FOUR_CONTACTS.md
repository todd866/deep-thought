# Four contacts that only pay together

[Lean](FourContacts.lean) · [Exact checks](check_four_contacts.py) · [Integer recursion](check_four_contacts.cpp) · [Reproduce](#reproduce)

Can a reversible system acquire a useful connection to its own past
if every partial connection costs heat and does nothing for it?

In this finite model, **yes**. Start with all four contacts disconnected,
an arbitrary wiring and an arbitrary memory. A proposed change of the
wiring can flip one contact. There is no instruction to finish the set,
test for parity or keep the cheaper arrangement.

* With zero, one, two or three contacts, the population gets exactly
  the same distribution of evidence, even given the whole past. Each
  additional contact increases the expected heat transfer.
* With all four, the population can acquire a persistent rule that
  answers a question about the last four events. Its present answer
  is one bit. Reproducing its responses to future events requires
  at least 16 distinguishable states.
* At the stated price of upkeep, the adaptive machine transfers less
  heat on average than a permanently disconnected copy, including its
  search. Raising the price can reverse that comparison without changing
  which rule forms.

The central distinction is between what **forms**, what **pays** and
what **remembers**. Different tests establish each. A control that
replaces memory by a shared fresh signal can also maintain the rule.

## What can change

Use the [reversible clock](CLOCK_DELAY.md) with its permutation π of
16 addresses. Its answer F is the first output bit, so eight addresses
give each answer. A fresh uniform unordered pair proposes to swap
destinations. Accept if the proposed answers agree on at least as many
observed pairs as the old answers. Keep the register and heat path of
the [five-wire relay](FIVE_WIRE_RELAY.md#what-each-device-does).

A proposal with the same answer at both endpoints always ties. Exchange
destinations and write their common answer at the head of a shift queue.
Use the [spent proposal label](CLOCK_DELAY.md#where-the-displaced-bit-goes)
to retain the displaced bit. Only the newest four bits W are read.
Write events come from rewiring. They are not measurements of the baths.

On a proposal with different answers, hold the queue. **If accepted,
flip one uniformly chosen contact.** Pick its index independently of
the comparison. A closed contact opens just as an open one closes.
A rejection changes neither wiring nor contacts. There is no further
test of the contact pattern.

This update respects the inverse. Undo the queue operation first.
The original comparison applies the transposition to both addresses
of every spent probe on acceptance. On that output, the same two scores
are recovered in the same order, and the two endpoints still disagree
exactly when they did before. So the comparison on the spent data
recovers the decision to flip. Use the retained index to undo the flip,
undo the comparison and reconstruct the preparation with the restored
inputs. `switch_twice` and `round_trip` check the abstract composition.
The comparison and queue constructions are detailed in the linked
earlier results.

## How pair interactions hide every partial connection

Two arms each fill four positions. At a closed contact i both take
Wᵢ. At a missing contact they take separate fresh fair bits. Within
each arm, toss a fresh independent coin on each edge of the chain

    0 — 1 — 2 — 3

and flip both endpoint bits when it comes up heads. Use independent
coins in the two arms. Call their outputs A and B. The five controls
for the next comparison are the four bits of A and the single bit
F(B). All auxiliary inputs and unused labels are retained. Reading
a control can use a reversible conditional permutation without
initialising a new register to its value.

Each edge flip preserves parity. The three flips generate each
even mask exactly once. Indeed, from the changes at sites 0, 1 and 2
one recovers the three coins successively. Thus a fixed input gives
a uniform output on its eight-word parity class. A single independent
fair input digit makes both classes equiprobable. Conditional even on
the other missing digits, that digit and the three coins give a
bijection onto all 16 words. Lean checks these bijections in
`closedLaw`, `openLaw` and `every_pair`.

Therefore the controls at every incomplete pattern are five independent
fair bits conditional on the prior state. This includes the case of
three closed contacts. Freezing any such pattern gives the disconnected
wiring dynamics with an extra bill for every closed contact.

When all four contacts close, the two arms are independent conditional
on W, each uniform on its parity class. The rule

    F(x) = 1 XOR parity(x)

then gives F(B) = 1 XOR parity(W) = 1 XOR parity(A). The five controls
always have an odd number of ones. The only way to dislodge this
rule by a decisive score gain would require all five controls zero.
In fact every proposed rule change loses by at least 1/500 in the
population score on every possible queue. This is checked over every
unlike proposal. Without an accepted rule change the contacts hold.
The other 56 proposals can continue changing the physical wiring.

At a uniform queue with this rule held fixed, any four controls have
the same joint distribution as under disconnection. The fifth-order
constraint is visible in the full set. This marginal statement does
not condition on the history of successful acquisition.

## What the rule remembers

For the installed reader, let the recent bits be a,b,c,d, newest
first. Read the fifth control now and after each of three zero writes.
The outputs are the complements of

    a XOR b XOR c XOR d,   a XOR b XOR c,   a XOR b,   a.

Adjacent differences recover d, c and b. The last answer recovers a.
All 16 recent words are therefore distinguishable by the same future
input. Any deterministic device reproducing the answers without
another source of past information needs at least 16 states. The
four-bit queue attains the bound. Lean checks this in `memory_cost`.
Every desired word is possible by four successive same-colour proposals
of the chosen colours. The test is at write times, with the rule
installed. It does not require a timer.

The answer also acts back on the population. On an even W the five
controls contain three ones on average. On an odd W the average is
two. The next probe uses the high mixing weight with probability
3/5 or 2/5 respectively. In the accompanying shift register this same
inverted parity rule has [common return six](FIVE_WIRE_RELAY.md#from-a-selected-rule-to-a-period)
in net heat units and toggles a payload bit at that return.

**A negative control.** After installation, substitute one common
fresh uniform word for W in both arms. The five controls still have
odd parity and the protective score margin still holds. But the
answer now agrees with the complement of the true history parity
only half the time, for each fixed history. Persistence alone cannot
establish either memory or a benefit specific to remembering.

## Does the connection actually form?

Use 32 million fresh probes per encounter and the [same thermal
preparation](FIVE_WIRE_RELAY.md#how-the-observations-form). For each
probe independently pick one of the five controls with replacement.
Its value sets the pair mixing weight to 125 or 2500. The number j
of ones among the five selects the population score table.

In the auxiliary comparison force acceptance for gains in mean sign
product of at least 1/500 and rejection for losses of at least 1/500.
Allow either outcome otherwise. The error estimate
[for fresh batches](FIVE_WIRE_RELAY.md#3-couple-back-to-the-physical-update)
bounds the conditional chance of a wrong decisive vote or a tape
cutoff by

    ε = 2⁻⁹⁰ + 32,000,000 · 2⁻¹²⁸ < 10⁻²⁷.

The proof works for any earlier history. The contact index is
independent of the vote. Near ties may be decided adversely before
that index is drawn.

### Counting all starting states

Classify the 12,870 balanced truth tables by their score profile and
the number n of even inputs on which they answer one. Refine repeatedly
by the histogram of all 64 unlike neighbours in the current classes.
Stop when the partition is unchanged. The exact check finds 93
classes. It verifies each member has the claimed histogram. Inverted
parity has a class to itself. This permits a common lower bound for
each class even when the full hidden states evolve differently.

For each class keep the number k of closed contacts and the newest
four bits w. The identities of the contacts need not be tracked.
With k < 4, the number j is binomial with five fair trials. With
k = 4, A has the parity of w. Its weight i occurs with probability
binom(4,i)/8 for that parity. Independently, F(B) is one with
probability n/8 for even w and (8−n)/8 for odd w. Hence all
probabilities for j are multiples of 1/64.

Start the lower value V at 10¹² for the installed state (inverted
parity and four contacts) and zero elsewhere. Each iteration bounds
the probability of installation at the next horizon. For a proposed
unlike neighbour g use

    S = 4 V(f,k,w)
    T = k V(g,k−1,w) + (4−k) V(g,k+1,w).

Omit zero terms at the endpoints. Let l and u count, in units of
1/64, forced and possible acceptances for this move. If T ≥ S set
a = l, otherwise set a = u. The contribution is aT + (64−a)S.
The choice minimises the expected continuation, since the index
of the flipped contact is still hidden. Sum these contributions
over all 64 unlike proposals with multiplicities. Add

    28 · 256 · [ V(f,k,w·0) + V(f,k,w·1) ]

where w·b is the queue after writing b. Divide by 120 · 256
and round down. Induction gives a lower bound uniform over the full
state, with the target absorbing in the auxiliary process.

After 1,000 encounters the minimum numerator is **152,132,571**
over all 7,440 entries. Restricted to initially disconnected states
it is **153,722,496**. Both bounds exceed 1/7,000 after dividing
by the scale. No initial alignment of queue, contacts or wiring is
required.

### Reliability

Take H = 100 billion encounters. Allow B = 280 million of those
for acquisition. Conditional iteration over 280,000 blocks bounds
the miss probability by (6999/7000)²⁸⁰⁰⁰⁰ < (3/8)⁴⁰. Couple the
actual and auxiliary comparisons up to the first error. The chance
of failing to install by B or subsequently losing the installed
state through H is at most

    δ = (3/8)⁴⁰ + H ε < 10⁻¹⁶.

This is a sufficient finite horizon derived by bounds. No experiment
was run for 100 billion encounters. The actual device can eventually
escape. At equal bath temperatures, probes instead have independent
uniform addresses. The [exchange symmetry](CLOCK_DELAY.md#two-controls-and-the-physical-limits)
gives uninterrupted rule survival over 200 encounters at most
(11/15)²⁰⁰ < 10⁻²⁶, even with all contacts closed.

## Does the saving cover the search?

The thermal price is an explicit part of this model. Each accepted
**unlike** exchange couples a fresh hot and cold bit by swapping their
occupations. Also give each already closed contact one such exchange
independently with probability r per encounter. Use the contact state
at entry. An idle pair passes through. Retain the bits and the random
labels. The changes are reversible, with the same guards in reverse
once the old pattern and comparison decision are recovered.

The two occupations have the same energy gap and excitation
probabilities 2/5 and 1/15. An exchange transfers −1, 0 or 1 heat
units from hot to cold, with mean 1/3. These auxiliary exchanges
do not affect the comparison. They define a model of dissipation
associated with changing a rule and maintaining a contact. Changing
the price does not teach the machine to minimise it.

Compare with a copy whose four contacts are permanently disconnected.
It uses the same proposal law and pays the same price for changing F.
Couple both machines to the same thermal preparation tapes. The
underlying probe heat then agrees exactly because the subsequent
mixing acts only on degenerate wires. Only the auxiliary currents
remain in the difference. Both machines receive the same inventory
of auxiliary bits, with unused pairs left untouched.

### A long individual run

Take r = 1/2048. Conditional on the prior history the mean current at
one step is (p + kr)/3, where p is the probability of changing F.
Every disconnected rule has p ≥ 1/160 − ε by the enumeration of
decisive gains. The corresponding sum of conditional means exceeds
208 million over H encounters.

In the adaptive device p ≤ 64/120 initially and p ≤ ε whenever the
installed state holds. On paths with successful acquisition and
retention the sum of conditional means is at most

    [B · 64/120 + H ε + 4H/2048] / 3 < 115 million.

These are predictable sums evaluated along paths. We do not condition
the probability law on future success. Subtract the stepwise means.
The resulting martingale differences have conditional range lengths
at most 2 for the disconnected copy and 10 for the adaptive copy.
The conditional Hoeffding bound for a one-sided departure t is
exp(−2t²/(H L²)) for range length L, by applying the bounded-variable
exponential estimate at each step and iterating.

Consequently, except with probability at most δ + exp(−45) + exp(−320)
< 10⁻¹⁵, the adaptive current is below 130 million and the disconnected
current above 200 million. **The adaptive machine transfers over
70 million fewer heat units**, counting the whole search. This is a
small difference against 32 million units of mean probe heat
*per encounter*. It measures heat saved in this circuit, not work
extracted or a numerical estimate for a physical organism.

### When the advantage reverses

Let O and C be expected output-table changes per encounter over
the same H, respectively disconnected and adaptive. Let K be the
expected number of closed contacts per encounter, averaged over H.
All three are independent of r. Expected heat saved is exactly

    H (O − C − rK) / 3.

Bound O in blocks of 2,000 steps using the same neighbour classes.
Start expected changes at zero. On acceptance use one plus the
neighbour's continuation, on rejection use the current continuation.
For the lower bound give more weight to the worse choice wherever
the score leaves a choice. Reverse that rule for the upper bound.
Use scale 10⁹ and round the two values outwards. The extrema after
2,000 steps are 39,671,746,953 and 201,725,579,889 in scaled units.
The block divides H. Allowing 2,000 ε on the per-step average for
possible disagreement anywhere in a block gives

    0.0198 < O < 0.101.

From acquisition and retention alone, C ≤ (B/H)(64/120) + ε + δ
< 0.0015 and K ≥ 4(1−B/H)(1−δ) > 3.98. Therefore the unique
break-even price for any given starting conditions satisfies

    1/220 < r* = (O − C)/K < 1/39.

At r = 1/2048 the expected saving exceeds 500 million heat units.
At r ≥ 1/39 the same learning process costs more than disconnection
on average. For a *fixed* incomplete set, each additional closed
contact costs exactly r/3 per encounter with no compensating benefit.
This comparison of fixed alternatives does not charge the adaptive
process twice for travelling between them.

## What remains supplied

No component measures savings or rewards a complete contact set.
The search is possible because costly, individually unhelpful changes
are allowed. The apparatus supplies candidate contacts, adjacent pair
couplings, a queue, a comparator and a rule for moving contacts on
output changes. Fresh labelled inputs and space for displaced information
are available. The calculation does not derive their origin, pay for
fabrication or reset, or show that the system could manufacture its
own parts with the saved heat. The four-way requirement follows from
the specified conservation of parity. No claim of universality or
empirical validation is made.

## Reproduce

From the repository root, use Python 3.10+, a C++17 compiler named
`c++`, and a built Lean 4.36.0 project with
[Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

    python3 -B atlas/check_four_contacts.py
    sh atlas/check-four-contacts.sh /path/to/mathlib4

The [Python audit](check_four_contacts.py) reuses the [exact scores](check_five_wire_relay.py),
checks the pair mixing and all 12,870 rows, and computes the disconnected
reward bounds. It builds the [integer recursion](check_four_contacts.cpp)
in a temporary directory and checks every entry at steps 1, 2 and 1,000
from the corresponding previous table with a second implementation
that lists all 120 proposals. The earlier clock notes link the
comparison, heat and register calculations.

The 34 Lean theorems cover the local bijections, conditional reversal,
isolated recurrence and price inequalities, memory bound and arithmetic.
The large finite counts are computations. The coupling, conditional
probability arguments and physical interpretation are on paper.
This is an AI-assisted mathematical construction with no priority claim.
