# Choice, chance and a reversible environment

A probability law answers how often something happens. A set of available
actions answers what someone can bring about. We can model the second
without assigning probabilities to the actions or specifying a rule that
selects among them. Whether any real agent has that freedom remains open.

## Control of a relationship

A one-bit state s, a goal g and a fair environmental bit b are given.
The agent may choose either action (g,u), where u is a bit. The goal
rules out actions with a different first component. The new state is

    s' = s XOR g XOR u

and the two signals are b and b XOR s'. Either signal viewed alone is
fair for each fixed state and action. The agent can secure agreement
or disagreement before b is revealed, by choosing u = g XOR s XOR target.
The relationship persists in the next state. The same initial world,
including the entire noise tape, permits both outcomes. This is a claim
about available interventions. A deterministic controller given a target
could implement the same formula. The model does not explain where the
target or the actual choice comes from.

## What an experiment can establish

For each known action and noise bit the device update must be bijective.
A hidden world also carries infinite past and future bit streams. Forward
moves one bit from future to past and updates the device. Backward undoes
both operations given the action. The action selector is outside this
reversibility claim.

For every finite horizon n, a plan can choose each subsequent action using
all previous observations. It cannot inspect unread noise. Compare two
ways of producing the full action and observation record.

* Pick one of the 2^n hidden prefixes uniformly at the beginning and run
  the controlled reversible world. Past and unused suffix are arbitrary.
* Branch with equal weight on a fresh fair bit after every action.

Theorem sameLaw proves equality of ordered lists including multiplicities,
so every test of the record has exactly the same distribution. Theorem
sameMenu lifts the equality to any common restriction on admissible plans.
No prior over plans is required. This compares ensembles for every finite
experiment. One fixed known tape need not look random. The model assumes
the same availability of actions on both sides and cannot infer from
observations whether an agent freely selected a plan.

There is an operational boundary. In resetTest, undoing the entire world
including its tape and repeating the same action always repeats the first
signal. Two fresh draws give different first signals in half of the four
branches. The first signal ignores device state, so resetting only the
device before a fresh draw leaves that comparison unchanged. Full tape
rewind is outside the ordinary forward experiment. This test distinguishes
reset conventions, without deciding what is metaphysically random.

Run `atlas/check-open-agency.sh` from the repository root. The checker
runs Lean on the source with Std and checks all ten public theorems for
unexpected axioms.

## When a choice appears only in the whole

Compare two actions through the laws P and Q of n binary outputs. They
may overlap, with no perfect decoder. Let D be their total variation
distance, L_i the distance after deleting coordinate i, and G the absolute
difference in the probability of seeing an even number of ones.

    G ≤ D ≤ G + ∑ L_i.

With equal prior odds, a full observation gives optimal success (1+D)/2.
Reading parity alone gives (1+G)/2. Thus if losing any one output hides
the difference completely, the one-bit readout matches the best possible
classification accuracy. This need not preserve all evidence, posterior
probabilities, or performance under unequal priors.

There is a stronger statement about the actual change in the distribution.
Write d(x) = P(x) − Q(x), χ(x) = (−1) raised to the number of ones,
and c = 2^(−n) ∑ d(x)χ(x). Then

    ½ ∑ |d(x) − cχ(x)| ≤ ∑ L_i.

If all L_i vanish, every even pattern gains exactly the mass each odd
pattern loses, or vice versa. The baseline distribution need not be uniform.
This extends [the perfect decoder case](BLIND_RIGIDITY.md). For approximate
hiding the sum matters. A small leak per coordinate can accumulate.

Proof idea. Multiply d by χ and average across each coordinate in turn.
Each step costs at most the corresponding deletion distance in half the
sum of absolute deviations. Earlier averages cannot increase this cost.
The final table is constant. Multiplying back restores the parity pattern.

Both coefficients in the first bound are sharp on paper. Uniform laws on
opposite parity classes attain D = G = 1 with no leakage. For n ≥ 2,
use opposite parity classes on all but one coordinate and append a fair
independent bit. Only deleting that last bit preserves a difference, giving
D = 1 and G = 0. These examples do not establish the origin of a choice.

Run `atlas/check-agency-gap.sh` for five Lean theorems about signed
tables and `python3 -B atlas/check_agency_gap.py` for small exact checks.
The classification interpretation assumes normalised laws and equal priors.

## A hidden choice can become locally visible, then disappear again

Take n binary cells in a line. Encode either choice by sampling uniformly
from the strings of the corresponding parity. Each tick replaces each
cell simultaneously by its XOR with its right neighbour. The last cell
stays fixed. The observer sees only the left endpoint, beginning at tick 0.
The evolution is reversible. Its inverse can require the whole suffix.

Let P be the smallest power of two at least n. A single reading reveals
initial parity exactly at ticks P−1, 2P−1, 3P−1, … . At every other tick
the endpoint has identical distributions for the two choices. The proof
pairs each initial state with one of opposite parity giving the same
reading, using an involution. This conclusion assumes the uniform
ensembles above. With arbitrary starting weights it need not hold.

By contrast, the first n endpoint readings uniquely determine the entire
initial row. No shorter initial history determines parity for every row.
Indeed the final cell cannot affect those earlier readings. Flipping that
cell pairs the two uniform ensembles without changing the shorter history.

| Cells | First tick with enough history | First informative snapshot |
| ---: | ---: | ---: |
| 8 | 7 | 7 |
| 9 | 8 | 15 |
| 16 | 15 | 15 |
| 17 | 16 | 31 |

Why the jumps? After 2^k steps the intermediate contributions cancel in
pairs. Each cell is its initial value XOR the value 2^k places to its
right, with zeros outside the chain. The first doubling to clear the
whole row restores the starting state. One tick before that, the endpoint
is initial parity because XOR along the stepped row telescopes. The proof
of necessity tests single spikes at power-of-two distances. For n = 1 the
only cell stays fixed and is itself parity at every tick.

The clock in this construction is supplied. A retained sequence can give
a lasting record where an instantaneous sensor repeatedly loses the
distinction. This example supplies neither an origin of time nor a law of
biological agency.

Run `atlas/check-parity-chain.sh` for the eleven Lean results, including
snapshot for n ≥ 2 and pairing for n ≥ 1. Run
`python3 -B atlas/check_parity_chain.py` to enumerate every initial row of
lengths 1 through 13 for two cycles.

## Which moments carry the collective bit?

At the earliest guaranteed deadline, tick n−1, the exact number of
endpoint samples needed is 2^w − 1, where w counts the ones in the binary
expansion of n. Decompose n into distinct powers of two. Add up each
nonempty subset and subtract one to get a tick to read. XOR those readings.

| Cells | Deadline | Indispensable ticks | Readings |
| ---: | ---: | --- | ---: |
| 9 | 8 | 0, 7, 8 | 3 |
| 15 | 14 | 0 through 14 | 15 |
| 16 | 15 | 15 | 1 |
| 17 | 16 | 0, 15, 16 | 3 |
| 1023 | 1022 | 0 through 1022 | 1023 |
| 1024 | 1023 | 1023 | 1 |

These are samples, not memory bits. One running XOR accumulator suffices
given the schedule and a clock. Later deadlines can reduce the sample
requirement, as the snapshot result shows.

The underlying symmetry is that running the same rule on the endpoint
history interchanges space and time. On a semi-infinite row the endpoint
trace is its own inverse. For a finite n-cell row the first n samples
can realise every binary word, by truncating that inverse. No missing
required reading can therefore be inferred from the others, even by a
nonlinear decoder. Two words differing at just that tick give opposite
parities. This argument also forces an exact adaptive reader to inspect
every required tick on each input, since the unseen alternative would
produce the same decisions.

To derive the mask, prepend zero to the history and evolve it for n
steps. The resulting endpoint equals initial parity. Each power-of-two
jump XORs two shifted copies, doubling the number of terms. Their offsets
are distinct subset sums. Only the empty subset contributes the known
prepended zero.

Run `atlas/check-chain-memory.sh` for nine Lean results. Mask.grow
encodes the binary expansion using strictly increasing powers, size
counts all offsets including zero, and exactMask gives the necessary and
sufficient set of retained readings through tick n−1. The adaptive
interpretation is a paper consequence. The enumeration above also tests
the formula for every initial row through length 13.

## Trading time for readings on the same chain

Fix n ≥ 1 and allow endpoint ticks 0 through D−1, with D ≥ n. Write
C(n,D) for the fewest readings at fixed times sufficient for exact
initial parity on every starting row. The decoder can be nonlinear.

Let P be the largest power of two at most D. Then

    C(n,D) = 1                            if n ≤ P
    C(n,D) = 1 + 2 C(n−P,D−P)             otherwise.

Theorem deadline proves this recursive budget is attained and necessary.
On paper it equals the minimum of 2^popcount(j) − 1 over n ≤ j ≤ D.
If the interval contains P, that minimum is one. Otherwise all candidates
have leading bit P. Removing it leaves the smaller interval and transforms
each cost by the same recurrence. A minimising j supplies a schedule via
the previous section, treating the extra j−n cells as zeros.

| Fixed cells | Allowed ticks | Minimum readings | One optimal schedule |
| ---: | --- | ---: | --- |
| 23 | 0–22 | 15 | Nonempty subset sums of 1, 2, 4, 16 minus one |
| 23 | 0–23 | 3 | 7, 15, 23 |
| 23 | 0–31 | 1 | 31 |
| 1023 | 0–1022 | 1023 | Every tick |
| 1023 | 0–1023 | 1 | 1023 |

For the lower bound, move the chain back one reversible step. The target
is now the initial endpoint and samples occur at times 1 through D.
When n > P, the first P readings including time zero can be prescribed
arbitrarily by the first P cells. The reading at P+t equals the reading at
t XOR the suffix chain's reading at t. The anchor P is indispensable.
For positive t ≤ D−P, an unpaired reading can be masked by adjusting the
corresponding freely chosen prefix value. Only pairs t and P+t constrain
the suffix. Theorem pairRule gives this equivalence for every schedule.

The full record is deterministic, the update is exact and the observer
has a reliable clock. The saving counts observations. It does not price
the waiting time, synchronization, noise, storage or physical energy.
The power-of-two timing comes from this binary update rule.

Run `atlas/check-chain-deadline.sh` for six Lean results and
`python3 -B atlas/check_chain_deadline.py` for all 917,506 schedules over
1 ≤ n ≤ D ≤ 15, checked by direct simulation and subset enumeration.

## Where reversibility goes when the boundary recedes

Keep the same update xᵢ ↦ xᵢ XOR xᵢ₊₁. Compare two state spaces.
One contains the n-cell rows extended by zeros. The other contains
every semi-infinite binary row. The first is reversible. In the second,
the all-zero and all-one rows both become all zero after one tick.

The trace T sends a row to its left endpoint history. Since T is its own
inverse, advancing one tick is equivalent in these coordinates to
discarding the first bit. For every m the correspondence

    x ↔ (first m endpoint readings of x, state after m ticks)

is bijective. Each infinite successor has precisely 2^m predecessors.
To reverse all of them given that successor, any auxiliary record must
distinguish at least 2^m alternatives. Saving the emitted bits suffices.
This is worst-case storage capacity. No probability law or heat cost
has been assumed.

### An exact account of the finite boundary

Fix the entire infinite successor y. For each possible missing history b
of length m, reconstruct its predecessor, truncate it to n ≥ m cells,
then advance the truncated chain m steps. The first n−m output cells
always equal the corresponding prefix of y. The final m cells run through
every binary pattern exactly once as b varies. In particular the edge is
a bijective encoding conditional on the common successor, not necessarily
a literal copy of b. For one step the all-zero and all-one predecessors
give truncated outputs differing only in the final cell.

For width w and duration t, truncation at w+t reproduces every cell in
the first w positions at every tick from 0 through t, including both
endpoints. The truncated trajectory is periodic. Thus if the boundary
location is unknown and unbounded, no bounded forward movie of this chain
establishes that the global update is many-to-one. A known upper bound
on length, an observation of the actual boundary, or a change of permitted
interventions can change the inference.

This resolves an apparent tension in the earlier timing examples.
Reversibility depends on which states are allowed. It survives on all
finite zero-extended rows, yet fails on their completion under agreement
on longer and longer prefixes. The argument concerns logical inversion.
It does not derive thermodynamic irreversibility or a physical arrow of time.

Run `atlas/check-chain-boundary.sh` for eleven Lean theorems including
uniquePast, storage, movie and edgeCode. Run
`python3 -B atlas/check_chain_boundary.py` for direct finite checks up to
ten cells. The counting and completion interpretations follow on paper.

## Which distinctions survive completion?

[InverseHorizon.lean](InverseHorizon.lean) generalises the boundary
example. Consider all one-sided binary rows with the topology of agreement
on finite prefixes. Let F be a continuous update. Finite rows are extended
by zeros. Assume every finite output has a preimage, as happens if F
permutes every fixed-length zero-padded state space.

Then F is bijective on the completion exactly when the following test
holds. For each earlier cell i, there is a number k(i) such that any two
finite rows whose outputs agree on their first k(i) cells must agree at i.
The bound may depend on the cell but must work across all chain lengths.
This test quantifies over unbounded sizes. It is not a finite decision
procedure.

More generally, take a continuous discrete-valued question g about the
past. Even when F is many-to-one, g is recoverable from the entire output
exactly when a single bounded output prefix suffices on the finite rows.
No surjectivity assumption is needed for this part. The same bound works
on the completion by approximating both inputs with finite truncations.

The key lemma collision permits a finite tuple of candidate pasts and
any clopen condition on them. One common output exists under that
condition iff finite candidates can satisfy it while their outputs agree
on arbitrarily long prefixes. The candidates may vary with the prefix.
Compactness gives a limiting tuple preserving the specified distinctions.
For example, one may require k candidate pasts to have pairwise distinct
first r bits for fixed r. Letting r drift would allow them to merge.

### Losing one bit can make every cell ambiguous

For the chain update, two rows give the same output exactly when they
are identical or global complements. The prior value of any one cell
is therefore ambiguous. Yet whether any two cells agreed is determined
by the XOR of all intervening output differences. In fact a continuous
discrete question survives exactly when it is unchanged by global
complementation. One initial reference bit restores every individual
value. The ambiguity is shared across the entire row.

This is a compactness result for the specified topology and observation
class. No conclusion about physical irreversibility or free will follows
from bijectivity alone. Gemini independently checked the general argument.
Run `atlas/check-inverse-horizon.sh` for the nine public results.

## A loss invisible at every lower order

For the semi-infinite chain, say an initial question survives m ticks
if every two starting rows giving the same entire current row agree on
its answer. We have no earlier readings. A question may be nonlinear.

For m ≥ 1, two original cells can still be compared exactly when their
separation is a multiple of the smallest power of two P ≥ m. The first
tick follows from the complement criterion. For m > 1, pairLaw uses the
finite chain's period through the trace transform. In particular, the
list of recoverable comparisons is identical at ticks 5, 6, 7 and 8.

The transition from P−1 to P is sharper for every P = 2^k.

* The parity of the first P original cells is visible at the endpoint
  after P−1 updates. After P updates even the whole current row cannot
  determine it.
* For every question depending on fewer than P original cells, its
  recoverability is unchanged across that transition. The cells can be
  arbitrarily spaced. Some questions were already lost.
* More generally, it is enough to miss a single residue class modulo P.

Why? Flip the initial cells at all positions in one residue class modulo P.
After P−1 ticks this complements the entire row. At tick P the effect
vanishes. These are exactly the two possibilities the last step merges.
A question already recoverable at P−1 survives P if and only if it is
invariant under that flip. Any question ignoring this residue class
automatically passes the test. The first P cells contain each class once,
so their parity fails it.

The result concerns exact recovery of original facts from a current
snapshot. It does not say that all small sensors give unchanged readings,
or that the transition itself is undetectable. In particular a sensor
that stored the endpoint one tick earlier still has the bit.

Run `atlas/check-chain-relations.sh` for six new Lean results and
`python3 -B atlas/check_chain_relations.py` for direct checks on periodic
differences through period 16. Gemini independently confirmed the pair
criterion. The general nonlinear threshold is proved in Lean.

## The exact order of loss at every tick

Each tick merges two possible current rows. How many original cells must
a question involve to be recoverable immediately before the tick and
unrecoverable just afterwards? On the semi-infinite binary chain the
minimum at tick m+1 is exactly

    2^popcount(m).

This counts original positions that the question depends on. It is
different from the single bit lost at each step, and from the number
of current cells needed to see it. The endpoint itself holds one sharp
example immediately before the update.

| Tick | Smallest number of original cells | One minimal set of positions |
| ---: | ---: | --- |
| 6 | 4 | 0, 1, 4, 5 |
| 7 | 4 | 0, 2, 4, 6 |
| 8 | 8 | 0 through 7 |
| 9 | 2 | 0, 8 |
| 1024 | 1024 | 0 through 1023 |
| 1025 | 2 | 0, 1024 |

Take all subset sums of the distinct binary powers in m, including zero.
The XOR of these original cells is the endpoint after m ticks. Exactly
the same set of offsets gives the indispensable observation times for
recovering parity on the finite m-cell chain by tick m−1, after dropping
zero and subtracting one from each remaining offset. For example, spatial
positions 0, 1, 4, 5 correspond to times 0, 3, 4 for five cells.

### Why even a nonlinear question needs that many cells

Group indices by the binary digits at the positions where m has a one.
Flipping every cell of any single group complements the entire row after
m steps and has no effect after one more. When adding another power P
to m, each group splits by the new digit. The P-step update compares
positions P apart, so either half of the split becomes the old group.

Consider any question that the final step destroys, and two starting rows
with different answers that merge at that step. On either row, the
answer changes if any one group is flipped. Every exact certificate for
the answer on that row must inspect at least one member of each group.
This includes a transcript of an adaptive deterministic reader of original
coordinates, since identical inspected values reproduce its path. The
argument charges positions, with no assumption of linear decoding.

Run `atlas/check-chain-order.sh` for the five Lean results. The theorem
certificate proves the per-input bound for every such witness pair.
Theorem dual relates the finite sampling rule to the disappearing spatial
parity. Run `python3 -B atlas/check_chain_order.py` for an independent
enumeration of linear readouts on periodic rows through period 16.

## The extra cell required for a nonlinear question

For a Boolean question call a constant XOR a parity of inputs affine.
Lean uses the equivalent identity g(x XOR y) = g(x) XOR g(y) XOR g(0).
A genuinely nonlinear question violates it. For tick m+1, with w ones
in the binary expansion of m, the exact minimum support is

    any lost question            2^w
    non-affine Boolean loss      2^w + 1.

The first theorem allowed nonlinear questions but its smallest witness
was parity. ChainGate.minimumAffine shows this limitation is necessary.
If no more than 2^w positions suffice, removing any one position leaves
at least one of the groups above unobserved. Flipping that group must
change the removed position, or the question would survive. Consequently
each support bit can be switched independently while complementing the
whole output after m steps. This realises every support pattern on a row
that evolves to a constant. Only two constant rows exist. The resulting
Boolean rule obeys the affine identity.

For the upper bound choose a power P of two strictly larger than m.
Take the endpoint after m steps AND the initial disagreement of cells
0 and P. The comparison is still computable at step m by evolving to P.
The endpoint uses the usual subset sums including 0, so the comparison
needs just one additional original cell. The double use of cell 0 matters.
Theorems nonlinear, disappears and tight verify the construction.
The position P can be far away. Counting support does not price distance.

### Boundary check

For m = 4 the semi-infinite example is (x₀ XOR x₄) AND (x₀ XOR x₈).
At tick five it loses recoverability. On an eight-cell ring x₈ is x₀,
so that gate vanishes identically. Direct enumeration gives minimum
nonlinear support four there. At tick eight there is no new nonlinear
loss on that ring, because after seven steps only a single independent
bit remains. The ring uses wraparound, unlike the zero-padded finite
chain discussed earlier.

Run `atlas/check-chain-gate.sh` for six Lean results and
`python3 -B atlas/check_chain_gate.py` for the first eight transitions
on rings of length 8 and 16. For each support the check counts Boolean
rules constant on the projected ambiguity classes, subtracting all affine
rules. These finite checks are separate from the semi-infinite theorem.

Gemini suggested the sharp witness and a further question. Is the minimum
support for algebraic degree at least d equal to 2^w + d − 1 for d ≥ 1?
The proposed witness ANDs the endpoint with d−1 comparisons to distinct
powers of two larger than m. The proof below settles this claim in the semi-infinite model.

## Exact support for every positive Boolean degree

At the transition from m to m+1 the smallest number of original cells
supporting a disappearing Boolean question of degree at least d ≥ 1 is

    2^popcount(m) + d − 1.

The minimum is attained with degree exactly d. Here degree means
algebraic degree over the two-element field. A coordinate difference
XORs the value before and after flipping that input. Lean tests degree
at least d by asking for d successive differences with a nonzero result.
For a finite Boolean polynomial each difference removes the selected
variable from terms containing it and drops the other terms. Thus this
test gives the largest monomial size in algebraic normal form. It does
not describe degree over the reals. For example, XOR of 1024 inputs has
Boolean degree one.

Write D = 2^popcount(m). Initially the support has to touch all D groups
from the partition above. Any question that survives m ticks is unchanged
when two whole groups are flipped together. Its coordinate differences
also survive m ticks, by linearity of the dynamics.

Keep a list of possible inputs and delete only the differentiated
coordinate at each step, even if other variables become irrelevant.
After each nonzero difference the list still meets at least D−1 groups.
Indeed, if deleting i were to leave two groups absent, flipping those
two groups together would act just like changing i on the previous list.
Invariance would make that difference zero. After d deletions at least
D−1 slots remain. This proves the lower bound, including D = 1.

For equality start with the endpoint after m updates. AND it with d−1
tests of the form x₀ XOR x_P, choosing fresh powers of two P > m
outside the current support. Each comparison survives the transition
and equals one on the initial row with only cell zero set. A second
row merging with that row retains the opposite endpoint before the
transition. Every added factor therefore preserves this witness of loss.
Differentiating in the new cell recovers the previous function, raising
degree by at least one. The lower bound rules out any larger degree.

The extra cells can be far apart. This is a count of original inputs,
not a bound on signal range or a cost in energy. The conclusion concerns
the question being lost, even though the update itself is linear.

Run `atlas/check-chain-degree.sh` for lowerBound, construction and
exactDegree. The proof uses d+1 for a positive degree in the last two
theorems. Run `python3 -B atlas/check_chain_degree.py` for an independent
truth-table check using distinct increasing powers of two, with 144526
assignments across 105 examples. Gemini proposed the formula and
reviewed the difference argument.

## How far a relationship must reach

For the one-sided update (Tx)ᵢ = xᵢ XOR xᵢ₊₁, suppose a question about
the original row has Boolean degree d ≥ 1 and can still be answered from
the complete row after m updates. Its original inputs must span at least
m+d consecutive cells, counting gaps. This is sharp even if we require
the answer to become unrecoverable on the very next update.

Lean proves this in ChainSpan.lean. Align the first bits of two preimages
by complementing one entire row if needed. Equal adjacent differences
then force agreement throughout the window. So each update shrinks the
window needed to express a surviving question by one. Substitution of
linear differences cannot increase degree. After m reductions we still
need at least d variables. For equality take AND of the first d updated
bits. The all-ones and all-zeros updated rows give opposite answers and
then merge. Run atlas/check-chain-span.sh and atlas/check-chain-degree.sh.

### A trade-off between reach and number of inputs

The following extension is a paper argument. Gemini suggested the parity
argument. At minimum width the question factors through d consecutive
outputs. Its truth table has odd weight because the coefficient of the
full degree-d monomial is one. No nonzero translation preserves an odd
set in a binary vector space, since translation pairs the points. Thus
every original cell influencing even one of those outputs is essential.
Their positions are the union of d consecutive translates of the odd
binomial coefficient positions in row m of Pascal's triangle.

For m = P a power of two ≥ 2, each updated bit is xᵢ XOR xᵢ₊ₚ
(where the offset is P). Within any window of width at most 2P those
pairs are disjoint. A quadratic question requires at least two outputs,
hence at least four inputs. Width P+2 suffices. At width 2P+1 take
the AND of updated bits 0 and P. They share one input, giving three
essential cells at 0, P and 2P. The same constant-row witness proves loss.
For P = 1024 the two minimum widths are 1026 and 2049 respectively.

Run python3 -B atlas/check_chain_span.py for 45 truth-table checks and
an independent projected-kernel search over all subsets at P = 4 for
widths 5 through 9. Minimum input counts are infeasible, 4, 4, 4, 3.

This chain is deterministic and many-to-one. It provides a control case
for the agency question. Even complete loss of a relationship from the
present row requires no choice. To allow genuine choice as a premise,
leave the selection among feasible actions open even at fixed complete
past and fixed environmental noise. Goal-directed control then asks which
outcomes the agent can secure across disturbances. Neither the existence
of alternatives in a model nor successful control establishes that nature
leaves such a selection open.

## Can an entire history reveal where actions matter?

At each tick i the action aᵢ may depend on every earlier output. A hidden
bit hᵢ supplies the background. The mask mᵢ says whether changing the
action would change this output with the background fixed.

    yᵢ = hᵢ XOR (mᵢ AND aᵢ)

Every infinite binary mask and background is allowed. For each fixed
policy and mask the map from backgrounds to outputs is bijective. Read
the actions back from the output history, then XOR out the masked actions.
Causality makes this inverse work in both directions. Even a decoder
given the entire infinite action and output history fails on some world.
In particular a completely ineffective action channel and a fully
effective one admit exactly the same individual records.

Repeat with the same background and mask under a second policy. An
alternative mask explains both records with one common background if
and only if it agrees with the original mask at every position where
the two realised actions differ. Thus the still possible masks have
one free binary coordinate per untested position. Always choosing zero
and always choosing one recover the whole mask by XOR of the outputs.
If the background changes arbitrarily between runs this inference fails.

This is a statement about possible histories. No distribution on infinite
streams was assumed. An effective action flips the response relative to
an unknown baseline. It need not guarantee a desired output. Even exact
recovery of causal influence leaves the origin of the action unsettled.

Run atlas/check-control-replay.sh for undo, realise, noDecoder, replay
and compatible. Run python3 -B atlas/check_control_replay.py to enumerate
all 128 three-round policies in ordered pairs across all masks and shared
backgrounds. Gemini independently suggested the XOR mechanism.

## Unique inference with no finite certificate

Keep the XOR model above and prescribe an action schedule in advance.
Assume each position of each hidden stream belongs to a residue class
on which that stream is constant. The period may depend on the position
and stream. No global period or uniform upper bound is required.

One infinite record determines both hidden streams exactly if and only
if **both actions occur in every residue class of every positive period**.
At a given position take a common multiple of its four local periods in
two candidate worlds. Action zero on this class compares backgrounds.
Action one then compares masks. Conversely, if a class misses one action,
a mask active just there can be cancelled by a periodic background.

Switching action at each positive perfect square works. For residue
0 ≤ r < p, the ticks r + 4p² and r + 4p² + 6p lie in consecutive
square blocks with opposite actions. Ordinary strict alternation fails
already at period two. Gemini suggested the residue criterion for global
periods. The Lean argument permits different periods at every position.

Yet for every N, *any* desired N control bits can explain *any* record
of length N. Compute the required background on this prefix, then repeat
both streams periodically with period N+1. The alternatives can depend
on N. There need not be one alternative that survives every N.

In the topology of agreement on finite prefixes, the inverse on admissible
histories is therefore nowhere continuous, even for one specified control
bit. The Lean theorem nowhereStable gives the explicit prefix witnesses.
Theorem exactDecoder uses classical choice and supplies no finite
algorithm. The model assumes exact local recurrence and unrestricted
periods. A known period bound or noise would change the inference problem.
This concerns causal influence under the specified law, leaving the
source of the actions open.

Run atlas/check-control-recurrence.sh and python3 -B atlas/check_control_recurrence.py.
The finite check enumerates every two-cycle schedule and hidden pair for
periods one to four, then tests the square witnesses through period 1000.

## Learning without knowing when to stop

The preceding discontinuity leaves room for an observer who revises an
answer. Under the same square schedule there is an executable learner
whose guesses eventually settle on each true mask bit, even if finitely
many observations were corrupted. The learner needs no period bound and
no notification that the last error has passed.

At stage n ≥ 1, keep the two adjacent action blocks from tick n⁴ up to
but excluding (n²+2)², a total of 4n²+4 bits. For a target i, compare
candidate periods r,s from 1 through n. Put q = rs. In each block starting
at t, read the position

    i mod q + q (floor(t/q) + 1).

It belongs to the desired phase modulo q and lies less than 2q ticks
from the start. Each block has room because q ≤ n². XOR the two readings
to make entry (r,s) in a Boolean matrix. Guess one if some row is all
ones. The entries can be evaluated on demand.

Let p be a common local period of the background and mask at i. If
p ≤ n and the two blocks are clean, every entry in row p and column p
gives the true bit. Each uses a multiple of p and compares opposite
actions. A true one therefore gives an all-one row. A true zero puts
a zero in every row. The observer need never identify p.

For example, at stage 10 a 404-bit block starting at tick 10000 suffices
for every position with a common local period at most 10, provided the
block is clean. This guarantee is conditional. The very same data admit
a different locally recurring world with the opposite bit. The theorem
is pointwise in the target. No simultaneous settling time for infinitely
many coordinates is asserted.

In Lean, stabilises treats a stream with arbitrary finite corruption,
finiteRecovery takes a block of exactly the indicated length via readBlock,
and canBeWrong constructs the opposing world. The two existing helpers
common and root in ControlRecurrence are now public. Run
atlas/check-control-recurrence.sh, atlas/check-control-learning.sh and
python3 -B atlas/check_control_learning.py. The Python check covers every
periodic pair for common periods 1 through 5 and a nonperiodic mask given
by the parity of the exponent of two in i+1. Its local period at i is
2 raised to one more than that exponent. No global period P works since
i+1 can be a power of two with exponent larger than the exponent in P
and of opposite parity. Gemini checked an earlier factorial sampling
idea. The paired construction here avoids that waiting time.

## There is no uniform limit on revisions

Suppose an observer eventually answers one question correctly in every
world with a constant control bit and a periodic background of unknown
period. Each guess can depend on any finite prefix, with the amount
of data allowed to depend on the observed stream. Actions may depend
on all previous responses through a fixed deterministic policy.

Pick the true bit in advance. Prescribe any finite succession of guesses,
each with any desired minimum duration in learner stages. Even after
fixing any finite response prefix, there is a single noiseless world
with that true bit and a background periodic from tick zero in which
the observer gives all those stretches of answers in order. Gaps between
stretches are allowed. The observer still eventually settles on the truth.

For the proof, first realise the specified prefix under the first desired
bit. Compute the background needed to reproduce the prefix using the
actions dictated by that prefix, then repeat the background word, padded
by one tick, from the beginning. Causality ensures the replay works.
Wait for convergence and the requested stretch of guesses. Preserve a
long enough finite prefix to fix those guesses. Repeat with each further
bit and finally the intended truth. Each step replaces the whole candidate
world. The final world alone witnesses every earlier guess. There is no
midstream switch of laws, no noise and no infinite sequence of reversals
in any one admissible world. The period can grow with the requested script.

Run atlas/check-control-revision.sh for extension, arbitraryPlateaus,
usesFinite, converges and exampleWorld. The last three apply the general
result to the square schedule observer. In Shows, parameter w specifies
w+1 consecutive stages. FiniteUse asks for finite dependence at each
stream, including streams outside the periodic class. The theorem assumes
a successful observer for the given policy. Some policies admit none.

Run python3 -B atlas/check_control_revision.py for all 256 eight-stage
scripts under both truths. The separate 100-stage example produces ten
alternating ten-stage stretches under constant zero influence. Its
background repeats every 100040004 ticks. This explicit construction
uses disjoint blocks, so it can specify the exact early stages for this
particular learner. The general theorem only promises ordered stretches.

## A known period ceiling makes certainty possible

Consider the noiseless constant-bit model y = h XOR (b AND a), with
background period at most P ≥ 2. Count readings from tick zero. A fixed
schedule needs exactly 2P−1 readings in the worst case. A single round
of feedback suffices in P+k readings whenever

    R = ceil(P/2),    2^k > 1 + R(R−1)/2.

For P = 1000 the fixed optimum is 1999 and 1017 suffice with feedback.
This bound counts observations. It does not budget computation or memory.

### Why a fixed schedule has a sharp limit

For any fixed actions a through tick 2P−3, build a background x of
period P−1. Start at zero and set x(j+1) = x(j) XOR a(j) XOR a(j+P)
for j from 0 through P−3. Repeat the first P bits of x XOR a to form
a second background y. The recurrence makes x = y XOR a throughout
the experiment. Thus opposite values of b give identical records.

Conversely pulse once at tick zero, then use zero actions. Any two
admissible backgrounds agreeing on ticks 1 through 2P−2 agree at zero.
For periods p ≥ q with p+q ≤ 2P−2, compare ticks p, p+q and q. Equal
periods are immediate. The remaining pair P and P−1 links consecutive
positions via jumps forward P and back P−1. The first recorded bit
therefore determines b once the rest fixes the background at zero.

### Why feedback helps

Observe P ticks with zero actions. For each possible period, repeat its
initial word to forecast k further bits. Each period p has a multiple
in (P/2,P], namely the largest multiple at most P. This is itself a
period, so R forecasts suffice. Even including inconsistent candidates
is safe. The XOR differences between all forecast pairs occupy at most
one zero word plus R choose 2 other words. Choose a k-bit action absent
from that list. The original forecasts and the forecasts shifted by
that action are disjoint. Membership decides b with certainty.

Fewer than P+1 readings cannot suffice even adaptively. Any first P
responses can be realised under either bit by computing the actions on
that history and repeating the required background word. The exact
adaptive optimum in general remains open here.

Run atlas/check-control-budget.sh for the Lean separation, period
reduction, adaptive bound and fixed lower and upper arguments. The proof
uses disjoint sets of possible outputs as its criterion for recovery.
Run python3 -B atlas/check_control_budget.py for an independent exhaustive
check through P = 10. The minimax recursion chooses an action, branches
on both responses, and succeeds when one hypothesis has no surviving
tapes. For P from 2 through 10 the adaptive optima are respectively
3, 5, 6, 7, 8, 9, 10, 12, 13. These small optima are numerical results.

## A periodic past with every possible short future

There is no universal constant C for which P+C readings always suffice,
even with feedback at every tick. For any positive k, if

    P ≥ k (2^(2^k) − 1),

there exists a P-bit record that admits every k-bit continuation under
background periods at most P. Consequently P+k readings can still leave
the two opposite causal hypotheses indistinguishable. This is a sufficient
construction size. Smaller witnesses can exist.

Start with an empty word. For each k-bit continuation w, replace the old
word U by U w U. On the last step pad the middle after w to reach P.
Each earlier U remains both a prefix and a suffix. Repeating the first
P−length(U) bits reproduces the whole P-bit record followed by w.
The word length after n unpadded steps is k (2^n − 1).

The adaptive argument uses two strictly periodic worlds. In the world
where every action matters, work through the prescribed prefix and XOR
out the actions dictated by that very history. Repeat the resulting P
background bits forever. The next k responses are now determined. In
the world where actions have no effect, select the period giving exactly
those k responses. The resulting worlds agree throughout the experiment.
The construction depends on the policy, which is fixed in advance and
can respond to every previous observation. Each world has one future.

For P = 1000 the k = 3 threshold is 765. The worst-case adaptive optimum
is therefore between 1004 and 1017 inclusive. P = 3 already needs five
readings by k = 1 and the preceding upper bound. The general gap remains
between an unbounded overhead on the scale of log log P and an upper
bound on the scale of log P.

Run atlas/check-control-branches.sh for the five Lean results including
allFutures and adaptiveCollision. Run python3 -B atlas/check_control_branches.py
for all 32768 deterministic four-tick policies at P = 3, 48 longer cases
and all sixteen four-bit suffix witnesses at P = 262140.

## The adaptive overhead grows doubly logarithmically

The preceding gap in growth rates closes for the noiseless model with
one fixed control bit, deterministic causal actions and unknown binary
background of period at most P. Let N(P) be the smallest worst-case
number of readings for exact recovery. Then

    N(P) = P + Θ(log₂ log₂ P).

For integers s ≥ 2 and 2^(2^(s+1)) ≤ P ≤ 2^(2^(s+2)), scaleLower
and scaleUpper give P+s < N(P) ≤ P+2s+8. The lower bound allows feedback
after every reading. The upper bound uses just one adaptive decision
after P passive readings. The asymptotic statement follows by taking
base-two logs twice. The leading constant in the overhead remains open.

For smaller explicit budgets choose k and l satisfying

    2k ≤ P,    ceil(P/2) ≤ 2^l (2k),    1 + R(R−1)/2 < 2^k,
    R = 2k + 2l.

Then P+k readings suffice by feedback. For P = 1000, k = 9 and l = 5
give 1004 ≤ N(1000) ≤ 1009. For P = 1000000, k = 11 and l = 15 give
an upper bound of 1000011. These sharpen the earlier sufficient counts.

### Counting distinct continuations

A border of length d is a prefix also occurring as a suffix. Every
admissible period has a multiple q in the upper half of 1 through P.
The observed word has a border d = P−q. Its k-bit forecast is the
window starting at d, since k ≤ P/2. We count different windows.

Consider borders shorter than 2B, with b the longest. For two others
d,e ≥ B whose windows end by b, the two forecasts agree. At offset i,
both values are copies of the bit at d+e+i−b by nesting the shorter
borders inside b. This leaves at most two representatives above the
cut, including b itself. Recurse below B.

An exception matters when d < b but d+k > b. The prefix of length b
then repeats with shift b−d < k. Repeated subtraction moves every
interior window to a start below k. The windows crossing the edge have
at most k possible starts. Stop the recursion here with at most 2k
representatives. For example, eight zeros, a one and eight zeros give
four different three-bit forecasts at borders 5 through 8. Gemini
suggested counting by halving border lengths. A blanket one-forecast
rule per scale misses these edge windows.

After l halvings the remaining interval has length 2k. The combined
list of at most R representatives covers every possible continuation.
The earlier pairwise XOR separation theorem now applies. This is a
reading bound and does not account for the time spent finding borders.

Run atlas/check-control-borders.sh for the seven Lean results and
python3 -B atlas/check_control_borders.py for direct comparisons on
92844 prefix and horizon pairs, including every binary prefix of lengths
2 through 13 and every positive horizon at most half its length.

## Two internal decisions fix the leading constant

In the same noiseless binary model the ratio of N(P)−P to log₂ log₂ P
tends to one. This sharpens the preceding order bound. The proof counts
observations only. It places no upper bound on the work or storage used
by the controller.

Start r readings earlier than before. For Q = P−r observe Q passive
responses and choose the r-bit experiment that separates every pair
of backgrounds with periods at most Q. After those readings one of
the two candidate backgrounds must require a period strictly above Q.
That side has at most r forecasts. The other side has at most 2k+2l
forecasts by the border bound. Avoid all cross-pair XORs by choosing
a k-bit word when r(2k+2l) < 2^k. The two candidate records are computed
from the same observations by undoing the known action under each
hypothesis. In particular no access to the actual period is needed.

For 2^(2^(s+1)) ≤ P ≤ 2^(2^(s+2)), s ≥ 2, set r = 2s+8,
e = ceil(log₂ r) and k = s+e+5. Theorem leading proves sufficiency
when r ≤ 2^e and e ≤ s+3. The chosen e satisfies these by growth.
Together with scaleLower this puts N(P)−P between s+1 and s+e+5.
The limit follows by division since log₂ log₂ P is between s+1 and
s+2 and e/s tends to zero. Lean proves the integer bounds. The limiting
argument is on paper. At P = 1000 theorem thousand gives a tighter
specialisation with 991 passive, nine first-stage and eight final readings.
This leaves 1004 ≤ N(1000) ≤ 1008.

### What would count as intelligence within the system?

Theorem internal supplies two fixed finite functions of earlier records.
The controller can be part of a closed system. The proof still supplies
its wiring, the tick order and the aim of distinguishing two hypotheses.
It establishes no cosmological claim about the origin of those features.

A stronger model would let coupling rules change through local interaction.
A candidate sign of learning would be that retained correlations improve
performance on fresh disturbances. Compare the intact system with one
whose records are shuffled between runs, preserving their distribution
and the available resources. Define success independently before comparing
them. A positive result would identify a causal use of memory. Explaining
where the effective objective comes from would remain a separate question.

Run atlas/check-control-split.sh and python3 -B atlas/check_control_split.py.
The finite test constructs the two action blocks from observations and
checks 4110 trials including both hypotheses for every period word up to
length ten at P = 10 and selected periods around the P = 1000 cutoff.

[Goal sensitivity](GOAL_TAPE.md) separates identical passive histories from control under a changed goal in a closed reversible system.
