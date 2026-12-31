# When a clock learns a direction from its own swaps

[Lean lemmas](WiringVote.lean) · [Exact counts](check_wiring_vote.py) · [Reproduce](#reproduce)

Three labelled wires can exchange neighbours. A short memory of the
last exchanges steers the next one. Start with a random memory, no
preferred direction and two reservoirs. Ask the machine to keep one
direction through 75 exchanges while advancing by at least 25 net
positions, a little over four circuits. Individual steps can go
backwards.

| Memory cells | Chance from random memory | Chance in stationarity | Mean exchanges between direction changes in stationarity |
|---:|---:|---:|---:|
| 1 | 4.26 × 10⁻¹⁰ | 4.26 × 10⁻¹⁰ | 4 |
| 3 | 0.146% | 0.153% | 12 |
| 25 | 80.25% | 92.75% | 1,041 |

All three machines use the same collision rule. They transfer the
same mean heat per exchange. The direction can outlast every bit
that helped choose it. **The machine renews its own preference by
acting on it.** Each particular preference eventually ends.

This moves beyond the [prescribed tour of wirings](GROWING_CLOCK.md).
There is no catalogue of permutations, separate direction switch or
external signal saying when a turn is complete. The voter, the memory
slots, the arrival sequence and the reservoir contrast are supplied.

## A competitive trap from one fixed task

Following the question posed by the [42 programme](https://github.com/todd866/42),
take 100 budget units, charging one unit per memory cell m. Each of
the remaining units earns one point for routine use and a further
point if the common clock completes the task. Call its success
probability A. The expected output is (100−m)(1+A).

| Cells | Output from random memory | Stationary output |
|---:|---:|---:|
| 1 | 99.0000 | 99.0000 |
| 3 | 97.1415 | 97.1484 |
| 25 | 135.1852 | 144.5615 |

Only odd lengths are allowed so the vote never ties. Selection insisting
on a gain at every two-cell addition cannot leave one cell. A direct
jump to 25 gains more than 36% from a random start. These examples
suffice to show a trap. They do not identify the best finite length.

For any budget B and success probabilities A,A′ at lengths m,m+2,
the exact test for improving output is

    (B−m−2)(A′−A) > 2(1+A).

The budget, the routine point and the sustained task are modelling
choices. The same task is available at every size. The interaction
law determines A. With only the sustained point, the three-cell
machine already beats one. A task allowing temporary losses of
direction would also need a different calculation. The budget measures capacity,
not joules.

## The reversible interaction

Use an odd number 2d+1 of distinct labelled wires across a line.
The three-wire case d = 1 is the clock. The more general system
allows every finite permutation to be reached by neighbour exchanges.
Use an odd tape length m = 2r+1. Each cell is an energy-degenerate
sign. Write c₁,…,cₘ from oldest to newest. Take the majority a of

    −c₁, +c₂, −c₃, …, −cₘ.

At each encounter, H and C are fresh independent equal-gap excitations
with probabilities 1/2 and 1/4. The hot rail here is a fair bit,
the infinite-temperature limit for a Gibbs bit. Equal inputs hold.
On unequal inputs set q = H−C. Conditional on activity, q is positive
with probability p = 3/4. Activity has probability 1/2.

1. Choose one of d neighbouring pairs of bonds uniformly, independently
   of everything else. Within pair b the bonds are 2b−1 and 2b.
2. Compute c = a q. Exchange the neighbours on the odd bond for +1,
   the even bond for −1.
3. Shift the tape, appending c. The expelled oldest sign u sets the
   outgoing rail difference H′−C′ = u, with one excitation in total.

The selector is retained. Unequal outputs identify activity. The
newest sign names the bond within the chosen pair. Undo the swap,
prepend the outgoing rail sign to the remaining tape and recompute a.
Now q = ac restores the incoming rails. No blank tape is required.
Each step is bijective on the enlarged state and exactly preserves
the number of excitations. This is logical reversibility with retained
outputs. Reversing the history requires those outputs.

The cold rail gains (q−u)/2 gaps on an active encounter. With a fair
initial tape, global negation of all tape entries preserves the input
law and negates every subsequent raw sign for the same q values.
Thus u has zero mean at every step. The same holds in the stationary
law below. Mean cold gain is 1/4 gap per exchange or 1/8 per encounter.
The model does not cost the construction of the voter, restoration
of the reservoirs, or operation of a physical processor.

## How a direction forms

Let s be the sign of the current permutation. A neighbour swap flips
s. In an analyst's coordinates the signed history is Y = s times the
alternating list above. A move writes the signed step X = sc and
shifts out the oldest entry. Surviving entries do not change because
both s and their alternating factors flip. Consequently

    R = majority(Y),      X = R q.

The voter has no need to compute permutation parity. In the three-wire
case X = +1 follows the six-cycle

    123 → 213 → 231 → 321 → 312 → 132 → 123.

Negative steps run the other way. Both directions are always possible.
For any size, each particular adjacent exchange has conditional
probability at least 1/(4d) given activity. Any desired wiring is
reachable in at most n(n−1)/2 adjacent exchanges on n wires, by moving
each desired label to its place. The resulting uniform positive
chance of a visit in a bounded block gives almost sure repeated visits
on the finite set. No claim of a deterministic bound on the waiting
time is needed.

Two six-step paths starting at 123 can return there with opposite
memories. With m = 3, one circuit in each possible direction leaves
opposite alternating triples. The very same next packet chooses
different neighbours. One may also place any reversible operation F
on the last edge of the six-cycle and its inverse on the reverse
edge. A circuit from 123 then executes F or its inverse. This is a supplied
program selected by a changing history. The index of a circuit
never enters the choice of moves.

## Stationary lifetime and a hidden heat current

Write Cₘ for the probability of a strict positive majority in m
independent signs with positive probability p. For a particular
signed word with k positive entries its stationary probability is

    πₖ = p^max(k,m−k) (1−p)^min(k,m−k) / (2 Cₘ).

To check balance let fₖ be 1−p for k ≤ r and p otherwise. Direct
substitution gives πₖ fₖ = πₖ₊₁ (1−fₖ₊₁). Thus the probability of
an (m+1)-word depends only on its total count, including at the
majority boundary. Summing out its first sign proves stationarity.
Every proposed next sign has positive probability, so this finite
signed-window chain has a unique stationary distribution.

The direction flips on a positive-majority word only if it has r+1
positive entries, its oldest entry is positive, and a negative sign
arrives. Counting both directions gives the exact stationary flip
probability per exchange

    hₘ = binom(2r,r) [p(1−p)]^(r+1) / Cₘ.

The long-run mean length of a run, counting each run once, is 1/hₘ.
This follows by dividing the number of exchanges by the number of
switches. It is different from a waiting time sampled at a random
instant. With fixed p > 1/2 it grows on the scale

    √m exp(γm),    γ = −½ log(4p(1−p)).

This follows from the central binomial estimate or its elementary
factorial bounds. At p = 1/2 the growth is only of order √m.

Choose the starting permutation uniformly and independently of the
stationary signed window. For a fixed signed step and pair selector,
the next permutation map is bijective. Its inverse uses the opposite
signed step at the new parity. Uniformity and independence persist.

Even a complete movie of the wiring alone then has exactly the
same probability in either direction. To see this, the signed
sequence is symmetric under simultaneous negation and also reversal.
For reversal, a longer word probability factors as the product of
its overlapping (m+1)-word probabilities divided by the product of
the interior m-word probabilities. Each factor is unchanged on reversal.
Shorter words follow by marginalisation. A reversed wiring path uses
the opposite signed steps in reverse order, with the selectors
reversed. The independent holds do not change the symmetry.

So a stationary observer of all the wires can miss the direction of
heat flow. This argument averages over both orientations and excludes
the tape and rails. Conditioning on a particular learned direction
breaks the symmetry.

## Exact finite counts

Count T active exchanges. Success requires the initial R to survive
all T transitions and net displacement in that direction to be at
least T/3. By symmetry condition on R initially positive. Until a
first failure, the appended signs are exactly the independent q's.
This reduces survival to all length-m windows having positive majority.

For T = bm, split the starting tape and subsequent input into b+1
blocks. In block i let kᵢ be its number of pluses and Pᵢ(t) the number
among its first t entries. Require every kᵢ > r. Put y₀ = 0 and
yᵢ₊₁ = yᵢ+kᵢ−r. At offset t between blocks i and i+1, the window has
kᵢ−Pᵢ(t)+Pᵢ₊₁(t) pluses. It has positive majority exactly when

    yᵢ + Pᵢ(t) < yᵢ₊₁ + Pᵢ₊₁(t).

Thus all paths with starts yᵢ and endpoints yᵢ+kᵢ must stay strictly
ordered. For these fixed counts the exact number is the determinant

    det [ binom(m, yⱼ+kⱼ−yᵢ) ]ᵢⱼ.

Use zero for invalid binomial indices. To verify the formula, expand
the determinant. Each term counts paths to permuted endpoints with
the permutation sign. Exchange the two tails at the earliest shared
vertex, choosing the first pair by index in a tie. This is an
involution reversing that sign. Surviving paths preserve order since
each height increment is zero or one. Only the identity pairing remains.
This cancellation counts unweighted paths, before any probability
weights are applied.

Keep only counts with 2Σᵢ₌₁…ᵦ kᵢ−T ≥ T/3. For a fair starting tape
multiply each determinant by 3 raised to the total count in blocks
1 through b, sum, then divide by 2^(m−1) 4^T. For the stationary
start also multiply by 3^k₀ and replace 2^(m−1) by the sum of
binom(m,k) 3^k over k > r. The audit uses this count for 25 cells
and a direct window recurrence at one and three cells. It compares
the two methods on 60 smaller cases.

## A bound independent of the large determinant

For a fair start, survival through the first m moves alone has
probability

    Lₘ = Cₘ − binom(m,r) 2^(−m) (Cₘ − 3^(r+1)/2^(m+1)).

Indeed the two-block determinant with counts k,l equals
binom(m,k) binom(m,l) − binom(m,k+l−r) binom(m,r).
The first term gives Cₘ. In the second, put h = k+l−r. For each
h sum the weights 3^l for l from r+1 to h−1, obtaining
(3^h−3^(r+1))/2. Substitution gives the displayed expression.

This is also a formation bound. With probability 1−O(1/√m), all
initial tape cells have been replaced before the starting direction
is lost. In the coupling with the starting direction multiplied by
a fresh biased word of length m, the two words then coincide. That
mixture differs from stationarity in total variation by at most
1−Cₘ, by conditioning the biased word to have the intended majority.

At each subsequent possible first switch, the independent q-stream
must have a majority downcrossing. Its unconditional probability
per position is Cₘ hₘ. For m = 25, T = 75 a union bound gives

    A ≥ L₂₅ − 50 C₂₅ h₂₅ − P(Binomial(75,3/4) < 50) > 0.75.

For any starting tape, survival requires positive majorities of the
independent q's on every disjoint full block. Hence A ≤ Cₘ^floor(T/m).
At three cells this gives at most (27/32)^25. At one cell all inputs
must be positive and A = (3/4)^75. These inequalities already prove
the trap. For a stationary start the analogous lower bound uses
1−75 h₂₅ in place of L₂₅−50 C₂₅ h₂₅, by a union bound in stationarity.

## How much memory does a longer task select?

Let T = ceil(exp(βB)), β > 0, and keep p = 3/4. For any sequence
with m/B tending to x, the disjoint-block bound forces A to zero if
x < β/γ. Indeed 1−Cₘ ≥ exp(−γm) times an inverse polynomial, just
from the mass at r positive entries. If x > β/γ, the switch bound
forces survival to one for either start. The net progress condition
also holds with probability tending to one by the law of large
numbers, since mean q is 1/2. No independence of overlapping windows
is assumed.

The limiting output per budget unit is therefore 1−x on the first
side and 2(1−x) on the second. At equality use the upper bound
2(1−x). Comparing x = 0 to choices arbitrarily close above β/γ shows
that every global maximiser satisfies

    m/B → β/γ     when 0 < β < γ/2,
    m/B → 0       when β > γ/2.

For example, take convergent subsequences of maximisers in [0,1].
The preceding bounds exclude every other limit. The leading terms
tie at β = γ/2. In both open regimes, strict incremental selection
starting at one eventually rejects the move to three, since the
possible bonus at three falls faster than 1/B.

The location of the jump depends on the routine point and the
completion rule. No general law of biological complexity follows.
The result shows how a time requirement and a thermal bias can
generate the opportunity curve in one specified contest.

## Reproduce

    python3 -B atlas/check_wiring_vote.py
    sh atlas/check-wiring-vote.sh /path/to/mathlib4

The Python audit exhausts 8,688 gate inputs, checks flow balance,
heat and switching on small chains, and compares all 4,374 six-contact
wiring movies to their reversals for three cells. It evaluates the
contest by integer arithmetic. The 17 Lean lemmas cover the active
gate and its inverse, sign and shift identities, stationary weight
algebra, the overlap inequality, example votes, binomial sums and the
performance comparison given the probability bounds. The probability
arguments, path counting and asymptotic optimisation are written proofs.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
AI-assisted model and verification. No priority claim.
