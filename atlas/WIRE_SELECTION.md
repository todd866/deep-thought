# A population can learn the wiring of a clock from paired observations

[Lean](WireSelection.lean) · [Exact checks](check_wire_selection.py) · [Earlier clock](CUBE_CURRENT.md) · [Reproduce](#reproduce)

The earlier eight-site clock worked with **one in 35** ways of addressing
its memory. Here the wiring starts uniformly random and keeps changing.
The population tries exchanging two connections. It keeps the change if
it would make paired observations produce the same output at least as
often in that sample. It never checks for a period, a correct answer
or a desired wiring.

With the input source below, the two most predictable rules are exactly
the two that give every starting register a five-step return. The machine
can keep one rule for a billion encounters even as all eight connections
move. The same rule also controls a separate bit. One version flips it
every five net steps, the other leaves it alone.

There is a price. To build up the chance of a working clock from 1/35 to
almost one, the mechanism must change the statistics of its spent
observations. The net loss of pairs with matching hidden parity obeys
an exact accounting identity. Once a working rule is installed, the
connections can continue to move without any further loss of those
matches for as long as the rule persists. Fresh heat still flows.

## What is supplied?

* A random permutation π of n = 2ᵏ addresses, k ≥ 3. The output F(x) is
  the first bit of π(x), hence balanced. No output bit is reserved as
  a reference. The full wiring can change by transpositions.
* A source of pairs of k-bit observations, a rule for comparing output
  agreement and fresh randomly chosen pairs of addresses to exchange.
* The reversible shift of [Cube Current](CUBE_CURRENT.md). A hot-to-cold
  unit transfer advances it, a reverse transfer undoes a step. When neither
  exchange occurs, the register holds. The current wiring controls the
  shift throughout each encounter, before the proposed exchange.

The signal has a specific symmetry. The update rule discovers which
partition of the addresses carries it. This construction removes the
fixed cube of contacts between memory sites. It retains structure in the
way observations are generated and in the way the reader uses them.

## Where the useful correlation comes from

For each pair prepare a fresh bit D by the [two bath exchanges](CUBE_CURRENT.md#one-reversible-encounter)
of the earlier model. The initial bit is fair. Hot and cold excitation
probabilities are 2/5 and 1/15. The first exchange always runs and the
second is enabled with probability 75/88. Then Pr(D=1) = 1/4 and the
expected net heat transfer is 1/4 unit per preparation.

Draw a uniform word X. Starting from X, independently decide with a fair
coin for each adjacent pair of positions whether to flip both. Finally
flip the first position if D is one, giving Y. The k−1 pair flips span
the even changes without repetition. Given X and Y, recover D from
the parity of their difference, then recover the pair flips starting
at the final position. Thus this is a bijection on the original 2k bits.
No prepared copy of X is needed. The order of positions can be changed
to any spanning tree, since removing a leaf determines its incident flip.

Write P(x) for +1 on even words and −1 on odd words. Then

    Q(x,y) = [1 + P(x)P(y)/2] / n².

Every proper projection of the 2k wires is uniform. At k = 3 any five
of the six wires have the same distribution as independent fair bits.
Both X and Y separately are uniform. Only the relationship is biased.
The controller receives the two words, with no supplied parity bit.

## How a comparison can be reversible

One encounter prepares m independent pairs. Let S(F,Z) be the number
in batch Z on which F gives equal outputs. Choose a uniform unordered
pair of distinct addresses, independently of the batch and past, and
let τ exchange them.

    If S(F ∘ τ,Z) ≥ S(F,Z), replace (π,Z) by (π ∘ τ, τZ).
    Otherwise keep (π,Z).

Apply τ to **both** members of every spent pair. The two scores after
this simultaneous change are the same two scores in the same order.
Consequently the decision repeats on inversion and applying the rule
twice restores the input. The comparison may be uncomputed. Retain the
chosen addresses, spent pairs, bath wires and labels for reversal. Undo
the exchange first to recover the old wiring and the original probes,
then undo the thermal operations and shift. The logical states are
energetically degenerate. This accounts for bare energy. The apparatus
for comparisons and retention of spent wires is supplied.

Accepted changes preserve the actual outputs on the correspondingly
rewritten old pairs. The comparison estimates how often outputs
will agree on **fresh** observations. A finite sample can mislead it.
Ties allow connections to turn over even when the output rule stays fixed.

## Why predictable outputs yield a clock

Use ±1 signs f for the first output bit. Let c be the uniform mean of
f(x)P(x). Balance gives mean f = 0, so the expected fraction of matching
outputs under Q is

    C(f) = 1/2 + c²/4.

Only f = P or f = −P achieves 3/4. To see the connection to timing,
the shift takes a register (a,x) with k-bit tail x to
(x, a XOR F(x)). On a separate bit y it performs y ↦ y XOR a.
When F is parity XOR b, any k+2 consecutive departing bits have XOR b.
Successive such equations give a return of the register after k+2
net steps and a change of y by XOR with b. Conversely return of even
the first register bit for every seed forces one of these two tables
by the [overlapping-word argument](CUBE_CURRENT.md#what-if-the-addresses-are-changed).
The working coordinate is net transfer. At k = 3 each rule also has one
fixed register seed, so a return need not have least period five.

Neither output convention is preferred. Complementing the first output
bit of every destination leaves all comparisons unchanged, with the same
heat and the same sequence of exchanges. The two histories then execute
opposite actions on y over each complete return after selection. The ambiguity can also arise from the **same**
initial permutation. At zero initial overlap, each of the two classes
of f has equally many even and odd inputs. Exchange even and odd inputs
within each class and apply this relabelling to the early probes and
proposals only. Their law is invariant, the initial f is unchanged,
and the two eventual signs are interchanged. Once the output rules
are complementary they stay complementary under a common future.
This is history dependence without a pulse announcing a training phase.

### Controls

1. Replace D at delivery by D XOR an independent retained fair bit.
   With the same thermal transfers, packets become uniform, even
   conditional on the transfers. The reversible comparison preserves
   the uniform joint distribution of wiring and fresh data. Thus at
   any fixed time the chance of a working table remains
   2 / binom(n,n/2), exactly 1/35 at eight addresses.
2. Relabel both words by the same invertible shear, for example
   (a,b,c) ↦ (a,b,c XOR a). Now the equally predictable rules are
   parity of just the last two bits and its complement. Relabel the
   proposals and the initial inputs to the wiring accordingly. The
   agreement and heat histories coincide, yet half the register seeds
   fail the five-step first-bit test on the optimal sheared rule.
   This control preserves the score. Some proper marginals change.

## Exact eight-address result

Take B = 10,240 initial encounters and H = 10⁹ subsequent ones. This
is an observation deadline. All encounters use the same mechanism.
The smallest positive integer m giving the following joint guarantee
with failure probability below 10⁻⁹ is **739 pairs per encounter**.

* A working rule is present at B and persists throughout H.
* In every consecutive 2,048 encounters of H each address changes
  destination at least once.
* Every eight consecutive encounters of H transfer at least five net
  units hot to cold. From each such starting boundary the first passage
  to five additional units supplies the register return and action above.

The mean preparation cost is 739/4 = 184.75 units of transferred heat
per encounter. This is a sufficient design in this family. A universal
energy minimum and biological applications remain open.

### Counting the transitions

Let n = 4r. Among the 2r even inputs let t have negative output. Balance
gives exactly t odd inputs with positive output. Put j = |t−r|, so that
|c| = j/r. Perfection means j = r. Write M = n(n−1)/2. Of M possible
exchanges, at j > 0 there are (r−j)² that move outward to j+1 and
(r+j)² that move inward to j−1. Each chooses one address from each of
two opposite mismatch classes, or one from each of the correct classes.
At j = 0 both directions improve, for 2r² outward choices. All others
leave j unchanged. These counts hold for every wiring at that level.

Consider one of the exchanges changing j. The two swapped positions
have opposite P values and opposite outputs. The difference of the
two agreement indicators is nonzero precisely when one observation
is inside these two positions and the other outside. The probability
is s = 4(n−2)/n² because the two positions have balanced P. Count a
vote as +1 when it favours the better of the two rules. For a move
between j and j+1, its mean is (2j+1)/(4r²) by C(f). Conditional on
being nonzero its mean is therefore (2j+1)/(4r−2).

| Current j at n = 8 | Better proposals | Worse proposals | Others |
|---:|---:|---:|---:|
| 0 | 8 | 0 | 20 |
| 1 | 1 | 9 | 18 |
| 2 | 0 | 16 | 12 |

The one-pair probabilities for (+1,−1,0) are (7,5,20)/32 at the first
boundary and (9,3,20)/32 at the second. The relevant decision uses
the **sum** of m votes.

### Deadline, retention and the sharp threshold

For either boundary the expectation of (6/7) raised to one vote is at
most 191/192. Thus at m = 739 a better proposal is accepted with
probability at least 7/8, including ties. From j = 0 the chance of
arriving in at most two encounters is at least
8(7/8)²/28² = 1/128. At j = 1 the one-encounter bound is larger.
The chance of missing first arrival by B is at most (127/128)⁵¹²⁰.

At j = 2 a worse proposal succeeds on a tie or worse for the installed
rule. The exact probability of leaving in one encounter is

    qₘ = (4/7) 32^(−m) Σ_{h=0}^m [zʰ] (3 + 20z + 9z²)^m.

The 4/7 is the probability of proposing a change across classes.
The [audit](check_wire_selection.py) expands every polynomial through
739 and independently counts the two critical tails by conditioning on
the number of nonzero votes. It finds

    min qₘ for 1 ≤ m ≤ 738   > 1.012 × 10⁻¹⁸
    q₇₃₉                     < 9.613 × 10⁻¹⁹.

Even if ordered at B, failure during H has probability 1−(1−qₘ)^H.
For qₗ = 1.012 × 10⁻¹⁸, the first two terms of inclusion–exclusion
give Hqₗ − binom(H,2)qₗ² > 10⁻⁹. Thus all smaller panels fail.

At every address a proposed swap with a different address of the same
output always succeeds. There are three such partners. Using just one
gives a conditional change probability at least 1/28. For heat, one
preparation has J in {−1,0,1} and mean 1/4, hence E[(3/4)^J] ≤ 31/32.
No independence between votes and heat is assumed. A union bound at 739
gives joint failure at most

    (127/128)^5120 + (B+H) q₇₃₉
      + 8H (27/28)^2048 + H (4/3)^4 (31/32)^(8·739)
      < 9.62 × 10⁻¹⁰.

## What the wiring consumes

At a fixed horizon let N count pairs of matching parity across **all**
incoming probes, and N′ the count after the spent probes are rewritten.
Set L = N−N′. This is a signed difference of counts. It can be negative
on individual paths. It is distinct from heat and from the number of
successful output comparisons.

On the reduced space of initial permutation, independent address proposals
and all probe batches, the law has density w = constant × 3ᴺ relative to
counting measure. The reason is the 3-to-1 odds between matching and
opposing parities. The entire update E acts as a permutation of this
space. Heat and register states can be omitted here because they never
control the wiring. For any event A on the final configuration,

    E_input [ 1_A(Eω) 3^(−L) ] = Pr_input(A).

Indeed w(Eω)/w(ω) = 3^(−L). Multiplying by w(ω) and changing variables
proves the identity. For A the event of a working table, write
q = 2/binom(n,n/2) for its initial chance. Then

    Pr(working at the deadline and L ≤ j) ≤ 3ʲ q.

In particular a working wiring with no net loss of parity matches occurs
with probability at most 1/35 in the eight-address experiment. This
statement is for a fixed deadline. It cannot be applied unchanged at a
time selected by watching for success.

If p is the final success probability, the same identity gives

    E[L] ln 3 ≥ p ln(p/q) + (1−p) ln((1−p)/(1−q)).

For 0 < p < 1 tilt the reference weights by p/q on A and by
(1−p)/(1−q) on its complement. These factors normalise. Apply
ln u ≤ u−1 to the tilted final weight divided by the initial weight
and average. Endpoint cases follow by limits. At the reliability
above the lower bound exceeds 3.23 net lost matches on average.
For just one encounter with one pair the exact enumeration gives
success 31/980, tilted success 1/35 and mean loss 15/196.

An installed perfect table can keep moving without changing N.
Every accepted transposition that stays on the same rule exchanges
addresses of like parity, preserving each individual parity match.
Maintaining the rule still uses fresh probes and baths. The count
identity does not identify the total energetic cost of a record.

## How the cost scales with the address count

Start at any wiring with j < r. Let T be the number of encounters until
the first visit to j = r. For n = 2ᵏ = 4r with k ≥ 3, a sufficient
condition for the following bound is

    m s ≥ 2048 ln(2n²),     s = 4(n−2)/n².
    M ≤ E[T] < 6n²,         M = n(n−1)/2.

This general estimate is conservative. The eight-address threshold above
uses the exact vote counts instead. Independent uniform guesses of a
complete wiring would take binom(n,n/2)/2 tries on average. Here the
number of exchanges tried grows quadratically in the **address count**,
which itself grows exponentially in the word length k. Rounding up the
sufficient m gives O(n³ log n) expected pairs until first arrival.
This comparison counts proposals and pairs. It gives no lower bound
for a different learning algorithm.

### Why the first few steps can succeed

Let b be the mean sign of a vote conditional on an informative pair,
oriented towards the better rule. Write U for the sum of m votes and
h(b) for the expectation of its sign, assigning zero to ties. The
number of informative votes is binomial with parameters m and s. Its
distribution is independent of b.

On [0,1], h is increasing and concave, with h(0) = 0. Condition on
the informative count. Zero votes give zero. For 2a votes, deleting
one uniformly at random preserves the expected sign. A strict majority
survives and a tie breaks fairly. For 2a+1 votes, the expected sign is
twice the binomial majority probability minus one. Its derivative is

    (2a+1) binom(2a,a) [(1−b²)/4]^a.

This is nonnegative and decreasing. Mixing the counts proves the claim.
For 0 < b < 1 set z = √((1−b)/(1+b)). When U ≤ 0 we have z^U ≥ 1. Thus

    Pr(U ≤ 0) ≤ E[z^U] = (1−s+s√(1−b²))^m ≤ exp(−ms b²/2).

The endpoints follow by continuity. For b ≥ 1/32 this probability
is at most 1/(2n²), so h(1/32) ≥ 1−1/n² ≥ 1/2.

For 0 < j < r put x = j/r. An outward proposal is accepted when U ≥ 0
at bias (2j+1)/(4r−2). An inward proposal is accepted when U ≤ 0
at bias (2j−1)/(4r−2). Both biases are at least x/4. Couple the
votes by the same informative indicators and uniform sign draws.
Increasing b can only increase U, so the two conditional acceptance
probabilities satisfy

    A_out − A_in ≥ Pr(U ≥ 0 at x/4) − Pr(U ≤ 0 at x/4) = h(x/4).

For x ≤ 1/8 the chord from 0 to 1/32 gives h(x/4) ≥ 8x h(1/32) ≥ 4x.
The more numerous inward proposals then have no overall advantage.

    (1−x)² A_out − (1+x)² A_in
      = (1+x²)(A_out − A_in) − 2x(A_out + A_in) ≥ 0.

Write a and d for the actual outward and inward probabilities per
encounter, including proposal probabilities. In this inner range
a ≥ d and a ≥ (r−j)²/(2M) ≥ 1/32, since A_out ≥ 1/2. At j = 0 both
directions point out and the same bounds hold. For x > 1/8 the
exponential estimate gives

    d ≤ (r+j)²/(2n²M) ≤ 1/(8M),     a ≥ (r−j)²/(2M) ≥ 1/(2M).

### Time to arrive

Define V(0) = 0 and increments wᵢ = V(i)−V(i−1) for 1 ≤ i ≤ r by

    wᵢ = 32i + 4M/(r−i+1)²,     w₀ = 0.

Before arrival the conditional expected increase of V is
a w_{j+1} − d w_j. In the inner range it is at least 32a ≥ 1.
In the outer range it is at least (3/4) a w_{j+1} ≥ 3/2.
The total possible increase is bounded by

    V(r) ≤ 16r(r+1) + 8M < 6n²,

using Σᵢ₌₁ʳ 1/i² ≤ 2 by telescoping. Stop at arrival or a deterministic
cutoff L. Summing the conditional bounds gives E[min(T,L)] ≤ V(r).
Letting L increase proves the upper bound. For the lower bound,
the final step must come from j = r−1, where only one of the M proposed
exchanges can finish. At each step before success the conditional chance
of arrival is at most 1/M. Summing the resulting geometric tail gives
E[T] ≥ M.

### How much observation keeps the rule?

From perfection a cross-class proposal has probability n/[2(n−1)].
It succeeds on U ≤ 0 at b = 1/2. The exact per-encounter exit
probability qₘ therefore satisfies

    (1/2) exp(−2ms) ≤ qₘ ≤ exp(−ms/8).

For the lower bound, no informative votes give a tie and
(1−s)^m ≥ exp(−2ms) since s ≤ 1/2. The upper bound uses the vote
estimate. The conditional survival probability over H encounters is
(1−qₘ)^H. For failure at most δ, with 0 < δ ≤ 1/2, we obtain

    necessary     m ≥ ln(H/(4δ))/(2s)
    sufficient    m ≥ 8 ln(H/δ)/s.

The first uses Hqₘ ≤ −ln(1−δ) ≤ 2δ and the second uses the union
bound. Thus the required number of fresh pairs per encounter scales
as Θ(n log(H/δ)) as H/δ grows within this family. Taking the larger
of the two sufficient budgets covers arrival in expectation and
subsequent retention. This rule keeps comparing even after success.

## Reproduce

From the repository root, use Python 3.10+ and a separate built project
with Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
python3 -B atlas/check_wire_selection.py
sh atlas/check-wire-selection.sh /path/to/mathlib4
```

The Python audit enumerates all 70 balanced rows, 28 address exchanges
and 64 ordered pairs at k = 3. It checks the exact exit tails and
joint bounds with integers and rational numbers, then samples the
general inequalities at widths 3 through 11.

Lean checks 22 theorems, including reversibility for arbitrary batch
size, score and drift inequalities, the potential bound, rational
implications of the eight-address counts and the weight and logarithm
identities. The probability model, concavity argument, stopping argument
and assembly of the results are proved here in prose. The exact tail
counts are checked in Python. AI assisted the derivations, code and
exposition. There is no claim of priority or empirical validation.
