# One archive value, arbitrarily many nearby answers

The 42 result at commit `9331ed8` fixes a record value and a starting
index before quantifying over all finite answer blocks. See
[TaskArchive.dense_class](https://github.com/todd866/42-private/blob/9331ed810ce0842a03e68635db8d33dc9d00d9a4/social/experiments/TaskArchive.lean)
and [TaskArchiveComparison.future_blocks](https://github.com/todd866/42-private/blob/9331ed810ce0842a03e68635db8d33dc9d00d9a4/social/experiments/TaskArchiveComparison.lean).
The [Deep Thought extension](ObserverArchive.lean) gives the questions
an explicit measurement protocol and weakens the domain premise.

## No individual waveform needs infinitely many active harmonics

Take binary sequences eventually equal to zero and set

    S_x(t) = sin t (2 + Σ_j 4^(−j) x_j sin(2^j t)).

This is a countable family of finite trigonometric polynomials. There
is no common bound on the last active harmonic. Every finite binary
prefix is possible. Let F be any map from waveforms to a finite set.
It may inspect the entire waveform, with no continuity assumption.

There is one eventually zero reference z and one index m such that
for every n ≥ m, every k and every k-bit word b, some eventually zero
x has all of the following properties.

* F(S_x) = F(S_z).
* Its first n dyadic sample amplitudes agree exactly with those of z.
* At every time |S_x(t) − S_z(t)| ≤ (8/3)4^(−n).
* The next k adaptive comparisons give b in order.

Thus the same archive value admits every finite answer block inside
arbitrarily small uniform neighborhoods of a single recorded signal.
Increasing n buys proximity. At any one chosen n ≥ m, the block
length remains unbounded. A different witness may be needed for each
word. An infinite all-ones continuation is impossible in this family.

## How the comparisons work

At index j use phase π/2^(j+1). Predict the amplitude from the bits
before j, setting the rest to zero. Set the threshold halfway between
that prediction and the prediction with bit j switched on. Their gap
is sin(π/2^(j+1))4^(−j). Later harmonics vanish exactly at this phase.
The question therefore depends only on the earlier answers and index.
The prefix can be obtained by the same procedure from index zero.
The finite record by itself need not supply that prefix.

The proof of density follows 42's finite exclusion argument with one
change. Every witness is required to be eventually zero. If a record
class misses a finite continuation, restrict to that continuation and
exclude the class. The empty-pool contradiction only needs a finite
prefix padded by zeros. Pick z in the surviving class with its common
prefix. Append any requested block after the first n bits of z and
use density to find a finite witness matching through that block.

## Information and physical limits

For each fixed n and k, choosing one witness per word requires at least
2^k distinct backup labels for exact recovery given the common record,
even if the common prefix is supplied. Under the uniform witness law,
the answer register has k bits of entropy conditional on that record.
The 42 reset theorem gives k k_B T ln 2 under its bath and clearing
assumptions. It concerns resetting that register while retaining the
common record. If the source or a correlated copy is also available
as side information, the conditional accounting can change. There is
no automatic heat charge for asking the questions. The distribution
can change with k. A single probability law on this countable family
cannot give uniform blocks of all lengths at a fixed offset, since
each individual stream would have probability at most 2^(−k) for
every k.

Every positive per-query adversarial threshold allowance δ eventually
exceeds (8/3)4^(−n). Shifting each requested threshold by S_x(t)−S_z(t)
then gives the exact reference comparison margin at every phase.
This hides the entire family of alternatives from any adaptive binary
observer under that error model. Exact decidability and reliable
access at fixed precision are different properties.

For institutional descriptions, a useful test is to specify the
allowed histories, the future questions, the side information and the
resolution. The theorem requires unrestricted finite extensions.
An infinite set alone does not ensure this property. For example,
sequences with at most one active bit cannot supply the word 11.

## Verification scope

Lean checks finite-witness density, the one-bit comparison, finite
support, dependence on earlier answers, uniform proximity, the joint
block statement and margin masking. The backup counting and probability
deductions above are written applications. The reset statement uses
42's model. No physical or cognitive substrate is inferred from it.

## One fixed population with unbounded answer entropy

Can a single probability law replace the changing populations in the
block theorem? Yes for unbounded entropy, with a constraint on its rate.
All entropy here is in bits and measures answers to deterministic
questions. No fresh detector randomness is counted as source information.

Choose the common prefix and offset n from localBlocks once, as late
as desired. Select one finite witness for every finite word. Define a
distribution on these witnesses by reading fair bits until the first
zero. If it follows j ones, keep reading until the total length L is
2^j. This fits because j+1 ≤ 2^j. Assign that word's probability to
its selected witness. The probability of j is 2^(−j−1), so all mass
is on finite words, although the mean length is infinite. The terminal
words are prefix-free. All selected waveforms share one archive value
and can be confined to any prescribed positive uniform radius by
choosing n sufficiently late before fixing the law.

Let A_k be the first k recovered answer bits after n. If the stopping
word is complete by k, the remaining answers are fixed by the chosen
witness, even if its continuation is nonzero. Its k-prefix has mass
2^(−L). If it is still incomplete, all fair continuations below that
prefix have total mass 2^(−k). The two cases cannot collide because
the prefix itself tells us whether stopping has occurred. Thus

    H(A_k | archive) = E[min(k,L)] = r/2 + k/2^r,
    r = ceil(log₂ k),  k ≥ 1.

In particular H(A_(2^r) | archive) = 1 + r/2. This gives 1, 2 and
11 bits at 1, 4 and 1048576 questions respectively. Under the 42 reset
assumptions the corresponding finite register has threshold
k_B T ln(2) times this entropy. No infinite register is reset. The
calculation assumes the fixed selection rule is known and no additional
correlated record is retained.

**A universal limitation.** For any fixed law on countably many
deterministic sources, pick a finite set of M sources carrying mass
at least 1−p. Revealing membership costs at most one bit. On that set
the answers take at most M values, and off it at most 2^k. Hence

    H(A_k | archive) ≤ H(A_k) ≤ 1 + log₂ M + pk.

First take k large, then p arbitrarily small. Entropy per question
tends to zero even if the questions change with the horizon. A positive
asymptotic rate for a single population would rule out these joint
assumptions. Random answers or a source changing during interrogation
would require separate analysis.

**No universal sublinear ceiling.** Given any nonnegative g(k) = o(k),
choose increasing finite lengths L_j ≥ j+1 so that g(k)/k ≤ 2^(−j−1)
for all k ≥ L_j. Keep the same header and stop at L_j. For
L_j ≤ k < L_(j+1), the event of at least j+1 leading ones has mass
2^(−j−1) and implies L > k. Thus E[min(k,L)] ≥ g(k) eventually.
The law is fixed once g is chosen. In contrast a fixed source law of
finite Shannon entropy bounds every deterministic answer entropy by
that source entropy. The infinite mean of the constructed stopping
length is a substantive assumption about the population.

[Lean](ObserverStopped.lean) checks simultaneous witness selection,
header capacity, probability normalization and the finite sum identities.
The prefix-probability argument, countable-support limit and arbitrary
rate construction are written proofs. [Exact tests](test_observer_stopped.py)
enumerate the [stopping tree](observer_stopped.py) with zero padding
through 15 answers and check dyadic horizons through 2^100. Padding
is a test convention. The entropy derivation permits any fixed witness
continuations.

## One scalar can yield one bit per question

Draw A uniformly on [0,1) once and hold it fixed. At each return to
phase π/2 the waveform sin(t)(2 + A sin(t)) reads 2 + A. A fixed
threshold repeats its first answer forever. Instead compare against
2 plus the midpoint of the remaining interval, retaining the upper
half on equality. After k queries the transcript index is floor(2^k A)
by successive halving. Every bin has mass 2^(-k). The return map is
the identity. All the uncertainty was present at the outset.

Fix any measurable finite archive and **any** record r of mass p > 0.
The conditional bin probabilities satisfy p qᵢ ≤ 2^(-k). Consequently
the transcript entropy in bits obeys

    k + log₂ p ≤ H(k | r) ≤ k.

Even the conditional entropy of the next answer averaged over histories
tends to one bit. By the chain rule each increment is at most one, so
the nonnegative deficits sum to at most −log₂ p. This allows missing
bins and deterministic early answers. It gives no guarantee for an
individual history. One real with unlimited precision is already an
infinite information resource. The rate cannot establish the number
of hidden coordinates or ongoing production of randomness.

## What a fixed error tolerance changes

Without side information, require an exact label for every amplitude
in [0,1] and every observed waveform uniformly within δ > 0 of the true
waveform. Even a decoder given the entire waveform must return a constant
label. Two amplitudes at distance ≤ 2δ admit the same midpoint waveform,
since the amplitude difference is multiplied by sin²(t). A finite chain
of such pairs connects any two amplitudes. Approximate reconstruction,
separated codebooks and independent random errors are different tasks.

With an additional exact archive, the chain only runs within each record.
For example, a record distinguishing the middle third from its complement
allows a noisy readout to distinguish left from right on the complement
when δ < 1/6. In general, partition [0,1] into M equal cells of width
≤ 2δ. Each cell and record pair admits at most one robust label by the
same midpoint argument. Thus at fixed record there are at most M labels,
however many queries are asked.

[Lean](ObserverScalar.lean) checks the phase comparison, the entropy
lower bound in nats given the probability cap, and the full waveform
constant-label theorem without side information. The distribution,
chain rule and archive extensions are written arguments.

## Which distinctions survive noise?

For the scalar waveform above, join amplitudes a and b when they share
an exact archive value and |a−b| ≤ 2δ. An unrestricted receiver can
recover a task exactly for every waveform error bounded by δ **if and
only if the task is constant on each graph component**. These are
components under finite chains of confusable pairs. Even a disconnected
set can be a single component at this scale.

Necessity follows by feeding the midpoint waveform to the receiver.
For sufficiency use just the peak sample. Choose any amplitude compatible
with that sample and the record. Every candidate lies within 2δ of the
true one and therefore gives the same answer. This proves existence,
with no computability or measurability guarantee on the decoder.

### A single equality can change the result

Take δ = 1/4 and let one archive value mean a ∈ {0} ∪ (1/2,1].
The other value covers (0,1/2], where the target is always zero.
The task asks whether a > 1/2. On the first record a strict peak
comparison y(π/2) > 2 + 1/4 recovers the answer. The zero amplitude
can reach equality and no positive amplitude in this record can.

Now allow arbitrary phases and adaptive thresholds, with each query
returning yes on y(t) ≥ h. No finite such tree works. On clean waveforms
of amplitude c every node is monotone in c and takes its current branch
through a short interval to the right. This persists along the finite
path. At c = 1/4 the tree must output zero because a = 0 can produce
that observation. Immediately to the right, a = c + 1/4 can produce
the observation and requires one. Both shifts obey the waveform bound
because the perturbation is multiplied by sin²(t).

This example depends on the half-open archive class, exact comparisons
and worst-case errors including endpoints. Allowing the strict test
removes the obstruction. Increasing δ by any positive amount creates
an actual overlap and defeats even unrestricted decoding.

[Lean](ObserverContact.lean) verifies the pair criterion, right stability,
strict readout on the difficult record and impossibility for finite trees
even on amplitude shifts. The graph interpretation follows by transitivity.

## When finitely many probes suffice

Let x be a hidden state, F its exact archive, G the desired label and
s(x,t) a scalar response continuous in x for each probe t. The probes
can index distinct sensors, phases or times. Allow every trace within
pointwise error δ ≥ 0. Consider the set of ordered pairs

    K = {(x,z) | F(x) = F(z) and G(x) ≠ G(z)}.

**If K is compact and the whole noisy trace plus archive determines G,
a fixed finite list of binary comparisons plus archive determines G.**
The list is chosen before seeing any answers. The state dimension and
the size of the probe family need no bound.

For each pair in K some probe must separate the clean readings by more
than 2δ. Otherwise the pointwise midpoint is admissible for both states.
Put a threshold strictly between the two error intervals. Continuity
makes this same test work on an open neighborhood of the pair. A finite
subcover gives the list. Each realized record and bit string now has a
unique label. This gives existence without an algorithm to find the list.
For a finite archive one can tabulate the realized answers. Ties cannot
destroy the separating test because both inequalities are strict.

A sufficient case is a compact state space with continuous archive and
task maps into finite discrete sets. Then K is closed in a compact product.
The half-open example above loses compactness as one amplitude approaches
1/2 from above.

### Compact states alone fail even with a smooth oscillator

Take frequency a in [0,1], constant archive, s(a,t) = sin(at), error
at most 1/4. Ask whether a is positive. Over the whole future the noisy
trace reaches at least 1/2 exactly for positive frequencies, by looking
at π/(2a) when a > 0. But for every finite horizon H ≥ 0 a frequency
1/(4(H+1)) can give an identically zero noisy trace on [−H,H].
Indeed |sin(at)| ≤ a|t| there. The conflicting pairs (0,a) approach
the diagonal, outside K.

Even an adaptive deterministic observer required to stop on every trace
fails. Run it on the zero trace. If it stops, its finitely many queries
have bounded times, and the slow oscillator can reproduce that entire
path. This is an obstruction to certifying silence. An infinite trace
predicate is stronger than a decision that must eventually enter a record.

[Lean](ObserverCover.lean) checks finite separation, the whole-trace
predicate and the bounded-horizon witness. It also checks the discrete
analogue where an isolated pulse misses any finite collection of probes.
The decision-path argument and compactness examples are written deductions.

## How many samples certify motion?

Consider silence versus a unit sine sin(at) with known initial phase,
positive frequency in [L,U] and arbitrary pointwise errors of magnitude
at most 1/4. Assume 0 < L ≤ U and exact choice of real sample times.
The number of point samples needed for guaranteed detection grows as
**1 + log(U/L)** up to constant factors, even allowing deterministic
adaptive sampling. This is a worst-case guarantee over the entire band.

**Upper bound.** Use times π/(5·4ʲL) for j from 0 through k−1,
where k ≥ 1 and U ≤ 4ᵏL. Each time covers frequencies from 4ʲL through 4ʲ⁺¹L.
Their phases lie in [π/5,4π/5], where sine exceeds 1/2. A reading
strictly above 1/4 therefore certifies motion, and at least one such
reading is guaranteed under motion. All times fit before or at π/(5L).
For chronological sampling take them in reverse index order.

**Lower bound.** Follow an adaptive observer on exactly zero readings.
Suppose it decides silence after k queries at times tᵢ. Give each
integer m from 0 through 16ᵏ a vector of k cells by reducing mLtᵢ
modulo π and partitioning [0,π) into 16 equal half-open intervals.
Two vectors coincide. Their positive index difference times L gives
a frequency in [L,16ᵏL] with absolute sine below π/16 < 1/4 at every
query. A single admissible noisy trace can equal zero at those times
and equal the true wave elsewhere. Repeated queries remain consistent.
Thus U ≥ 16ᵏL rules out a correct decision on this path. No constraint
on how long the observer can wait enters this bound.

The two ends of the spectrum play different roles. Without a low
cutoff, finite duration can hide slow motion even under continuous
monitoring. Without a high cutoff, any finite set of instantaneous
samples can miss fast motion even with a low cutoff. A sensor integrating
over an interval is outside the point-query model. Neither argument
assumes a probability distribution on noise.

[Lean](ObserverBandwidth.lean) checks the phase cells, simultaneous
alias witness, sine window and geometric schedule. The adaptive path
and conversion to a sample complexity bound are written deductions.

### Four fixed observations are optimal over a 256-fold range

A fixed schedule can be defeated by a common transcript other than zero.
Use six cells per coordinate in the pigeonhole argument. For any k
fixed times this yields a frequency in [L,6ᵏL] whose phases lie within
π/6 of multiples of π, hence all absolute sines are below 1/2.
Report half the clean signal at each sample. These readings are within
1/4 of both silence and motion. The same observation is used at repeated
times. No decoder can classify both cases correctly.

For k = 3 the witness has frequency at most 216L. For k = 4 the schedule
above with j = 0,1,2,3 reaches 256L. Thus exactly four fixed observations
are needed whenever 216 ≤ U/L ≤ 256. The midpoint transcript depends
on the chosen times. Feeding it to an adaptive observer could change
those times, so the adaptive minimum at ratio 256 remains three or four.

Lean checks the midpoint witness and the schedule index bound.
[Exact rational tests](test_observer_bandwidth.py) exercise the original
construction on 156 schedules, the six-cell obstruction on 343 ordered
triples and the window endpoints through j = 100.

### What random timing buys

Fix the frequency before the observer draws its times. Sample uniformly
on [0,π/L] and declare motion when the absolute reading exceeds 1/4.
There are no false positives. In phase coordinates the interval has
length A = πa/L ≥ π. Each complete π-block has length 2π/3 where
|sin| > 1/2. The complete blocks occupy at least half the interval
since floor(A/π) ≥ A/(2π). Thus one sample detects with probability
at least 1/3 even against bounded errors chosen after sampling.
With k independent times, miss probability is at most (2/3)ᵏ for
each fixed frequency, uniformly over an unbounded upper spectrum.

This written bound requires genuinely continuous timing. For any finite
collection of random seeds with finite silent paths, pool all times on
those paths. The simultaneous alias witness gives one frequency that
fools every seed on an unbounded band. Even for countably many seeds
one can pool a finite subset of mass arbitrarily close to one, so
worst-case miss probability has supremum one if silence must always
be classified correctly. The distinction is between a fixed frequency
before random sampling and a frequency chosen to defeat a realized
schedule. The noise itself need never help.

## Random bits versus clock resolution

Keep the noise bound 1/4, known zero phase and unit amplitude. Write
x = a/L in [1,R] and measure time in units π/L. A one-sample observer
draws a time q after the frequency is fixed, reporting motion exactly
when the absolute reading exceeds 1/4. Silence never triggers it.
A slot guarantees detection exactly when |sin(πxq)| > 1/2. Otherwise
a reading halfway to zero defeats it. This same noise rule works
simultaneously on all failing slots.

**A finite example.** At R = 256, five fair bits select one of the
[32 listed ticks](observer_menu.py) with q = tick/1024. At least 11
of the 32 slots guarantee detection for every frequency. The minimum
11 is attained at x = 1280/177. For each slot the good intervals are
n+1/6 < xq < n+5/6 for integers n. The exact rational sweep checks
both band endpoints and every interval boundary, removing exits before
counting and adding entries afterwards. Open gaps between events cannot
have fewer successes than both endpoints. [Tests](test_observer_menu.py)
include coincident edges and a direct count at the witness. This
is a feasible menu, with no claim that 32 slots are minimal.

**General upper bound.** A menu of order 1 + log R slots suffices for
success at least 1/3. Use grid frequencies b = 1 + j/800 up to R
for nonnegative integer j. For each b, a uniform draw t in [0,8]
lands in a core n+1/5 ≤ bt ≤ n+4/5 with probability at least 1/2.
Indeed the complete unit blocks occupy at least 8/9 of [0,8b] and
the core occupies 3/5 of each. For N independent draws let S count
core hits at b. Independence gives E[2^(−S)] ≤ (3/4)^N, so

    P(S < N/3) ≤ (2^(1/3) · 3/4)^N.

The base is below one. Take N a power of two making this bound times
the number of grid frequencies less than one. By the union bound some
single list works at all grid points. Round each time down to a multiple
of 1/D with D = ceil(100R). For any x take its lower grid point b.
Then |xq−bt| ≤ R|q−t| + 8|x−b| ≤ 1/50 < 1/30. Every core hit survives
as a strict hit. The continuous draws prove existence offline. Runtime
uses just log₂ N fair bits to index the stored list.

**Lower bounds.** At R ≥ 6^m any m times share a frequency on which
none guarantees detection, by the six-cell midpoint argument. Thus the
menu needs more than floor(log₆ R) slots. Even under unequal weights
the heaviest m = floor(log₆ R) slots have combined mass at most 2/3
for success at least 1/3. For m ≥ 1 each remaining slot has probability
at most 1/m, so Shannon entropy is at least (log₂ m)/3. Consequently
both the optimal fixed seed length and the optimal time-choice entropy
grow as Θ(log log R) for large R. This is a one-sample minimax statement.

Clock resolution is a separate cost. On the common grid q = integer/D
with integer D ≥ 1, x = D gives zero at every tick. Thus D must exceed
R even with unlimited random bits. The 32-slot example also fails at
x = 1024. These precision claims assume that specific grid convention.

[Lean](ObserverMenu.lean) checks the strict detection implication,
rounding transfer and common-grid blindness. The counting certificate
is Python. The probability and entropy bounds are written proofs.

## Removing the shared phase

Let the clean reading be sin(π(xq+p)) with x in [1,256] and arbitrary
initial phase p fixed before any random draw. Reduce p modulo one for
absolute detection. Keep the same threshold and error bound.

**Four fixed observations now fail.** Choose one sample s as origin.
For k remaining times apply the six-cell midpoint construction to the
differences from s. In angular units choose the initial phase −as.
The first reading can be zero and the others can be shared with silence
at some a in [L,6ᵏL]. Three remaining samples cost at most 216L.
The [six-sample argument](#six-fixed-observations-are-optimal) below
sharpens this to an exact minimum of six. For the known-phase case
it was four. These are fixed schedules, with exact normalized times.

**One random observation.** Divide the listed ticks by 1024. The
original menu falls to 9 guaranteed hits out of 32 in the worst case.
FREE_TICKS restores 11 out of 32 with the same five fair bits.
At x = 512/3 and p = 1/6 exactly 11 slots survive. The guarantee
requires the same unknown phase across all possible choices. If the
phase could be chosen after seeing the selected tick, any one tick
could be forced to zero.

**Exact continuum check.** A slot can fail precisely within the closed
arc [−1/6,1/6] modulo one. For each frequency, maximizing failures over
phase amounts to finding the most points in a closed arc of length 1/3.
Slide its left edge forward to the first contained point. No point
is lost. Enumerate this anchor and count relative phases in [0,1/3]
modulo one. Each relative phase varies linearly with frequency before
reduction. The [rational sweep](observer_menu.py) adds entries before
counting and removes exits afterwards, so it includes both boundaries.
The count between events cannot exceed both neighboring endpoint counts.
[Tests](test_observer_menu.py) check ties, repeated slots and the reported
witnesses. [Lean](ObserverFreePhase.lean) verifies the origin shift and
the failure arc implication. The success implication follows from
ObserverMenu.detect with normalized phase xq+p. The finite menu counts
are computational certificates outside Lean.

**Asymptotic cost.** The order Θ(log log R) for random bits also holds
without phase alignment. For the upper bound repeat the menu argument
with t uniform on [0,16], a frequency mesh of 1/1600 starting at 1 and
a phase mesh of 1/100 on [0,1). For any mesh pair the translated phase
interval loses less than two units to partial blocks, leaving at least
7/8 of its length in whole blocks. Core probability is at least
(7/8)(3/5) > 1/2. The union bound still covers only O(R) mesh pairs.
Rounding time, frequency and phase costs at most 3/100 in total,
strictly below 1/30. The zero-phase lower bound continues to apply.
This extension is a written proof.

## Six fixed observations are optimal

For a unit sine with unknown initial phase, normalized frequency
x in [1,256] and pointwise error at most 1/4, the exact minimum is
**six fixed point observations**. The known-phase minimum is four.
No restriction on waiting time is needed for the lower bound.

**Six suffice.** Use normalized times (0,1,38,65,78,86)/257.
The [closed-arc sweep](observer_menu.py) gives minimum hit count one.
The [independent gap check](test_observer_menu.py) sorts the six phases
modulo one and checks that every circular gap is strictly below 2/3.
A first failure would require a gap exactly 2/3, since the maximum
circular gap varies continuously even when points cross. Thus it suffices
to check the endpoints and frequencies where a pair difference modulo
one is 1/3 or 2/3. Both calculations are exact rational arithmetic.
Replacing 257 by 258 fails at x = 1. Extending the original band to
x = 257 makes all six phases coincide at its new endpoint.

**Five fail.** Subtract the earliest time from all five, absorbing this
translation into the unknown phase. Write the resulting times as
0, t₁, t₂, t₃, D with 0 ≤ tᵢ ≤ D. If D ≤ 1/3, take x = 1. All phases
already lie in a closed arc of length 1/3. Otherwise set h = ceil(D)/D.
Then 1 ≤ h ≤ 3 (split at D = 1) and hD is integral. At every frequency
that is a positive integer multiple of h the two endpoint phases agree.

For m = 0,…,79 label the three interior points by the integers
floor(24 m h tᵢ). Add offsets uᵢ − u₀, then reduce modulo 24. Here
u is a four-tuple from {0,1,2,3} with minimum zero. There are
4⁴ − 3⁴ = 175 choices. At fixed m all labels are distinct as triples,
since the differences belong to [−3,3] and the minimum fixes the
common translation. But 80 × 175 > 24³. Two triples coincide at
different indices m > n with offsets u and v.

Take x = (m−n)h and phase p = (v₀−u₀)/24. Then 1 ≤ x ≤ 237.
For each interior point 24(xtᵢ+p) differs from a multiple of 24 by
vᵢ−uᵢ plus a difference of two fractional parts. Its absolute residual
is below four. At either endpoint the residual is at most three.
Thus every phase lies within 1/6 of an integer. For any five times the
half-signal readings are consistent with both motion and silence.
The same proof covers repeated times and shorter lists by padding.

[Lean](ObserverSix.lean) checks the offset count, injectivity, collision
and residual bound. [The failure arc](ObserverFreePhase.lean) converts
such a residual into an ambiguous reading. The choice of h and assembly
of the lower bound are written steps. Both upper checks run in Python.
The result concerns fixed sampling and leaves adaptive timing open.

## Many oscillators on one channel

The six-sample result assumes exactly one unit sine. Here is an exact
comparison with many modes in a much narrower band. Fix n ≥ 1 and
give the observer the frequencies

    xᵢ = 1 + (2i+1)/(4n),   0 ≤ i < n.

All lie strictly between 1 and 3/2. The sensor reads the sum of
aᵢ cos(πxᵢq) + bᵢ sin(πxᵢq) over i at normalized time q. Distinguish
zero from any coefficient vector v with sum of squares one. Some
coefficients may vanish. Error is bounded by δ pointwise, with no
probability law. The unit norm is a signal convention, not a claim
about thermodynamic energy.

**Exactly 2n samples are necessary and sufficient for 0 ≤ δ < 1/(2√2).**
Follow any deterministic observer on its all-zero path. Fewer than 2n
samples define a linear map with nontrivial kernel. Normalize a kernel
vector. The distinct frequencies ensure a nonzero waveform, as the
schedule below also proves. It produces exactly that silent path, even
without noise. This includes adaptive point queries.

For sufficiency sample at q = 2j for j = 0,…,2n−1. The row of the
sampling matrix A contains the cosines and sines of (2i+1)jπ/(2n),
since the carrier contributes 2jπ. Each row has squared norm n.
Rows separated by m > 0 have inner product

    Σᵢ cos((2i+1)θ) = sin(2nθ)/(2 sin θ) = 0,   θ = mπ/(2n).

Thus AAᵀ = nI. Since A is square, AᵀA = nI as well. The 2n clean
readings have squared sum n, so some magnitude is at least 1/√2.
A reading of magnitude greater than δ certifies motion. For this
schedule each omitted sample hides a specific waveform, the normalized
row corresponding to the omission.

**Sharp noise boundary for fixed schedules of length 2n.** A singular
matrix already fails. Otherwise let cᵢ be the columns of its inverse.
Each has norm at least 1/√n because its inner product with row i is
one. Choose signs one at a time so adding ±cᵢ increases the squared
norm by at least ‖cᵢ‖². The resulting inverse image of a sign vector
has norm at least √2. Normalize it to obtain a unit vector whose
readings all have magnitude at most 1/√2. Half those readings are
compatible with both hypotheses at δ = 1/(2√2). This argument does
not establish an adaptive noise ceiling.

**Observation time matters too.** For n ≥ 2 take the first two cosine
coefficients to be 1/√2 and −1/√2. Their sum in the channel has
magnitude at most π|q|/(2n√2) by the cosine Lipschitz bound. At error
1/4, even continuous observation through q = n/(π√2) can return zero.
The growing time arises from the shrinking frequency gap. Band limits
alone do not bound the number of independent amplitudes, or the time
needed to resolve their cancellation.

[Lean](ObserverModes.lean) verifies the kernel lemma, trigonometric
sum, row products, a peak above 1/2 at the stated squared sum, and the
inverse-column sign inequality. The sharp constant, matrix assembly,
time bound and adaptive argument are written deductions.
[Numerical tests](test_observer_modes.py) exercise the actual carrier
frequencies, omitted rows, the equality case and early cancellation.

## A fixed sensor budget changes the limit

The preceding 2n-sample design gives every mode gain one. On the unit
coefficient sphere each sampling row has norm √n. Increasing n therefore
also increases the sensor's maximum response. To hold this resource
fixed, let mode i contribute

    gᵢ rᵢ cos(πxᵢq − 2πpᵢ),    gᵢ ≥ 0, rᵢ ≥ 0, Σ rᵢ² = 1.

The gains and frequencies are known and fixed. Amplitudes and phases
are unknown. The squared norm of the scalar readout on the full space
of sine and cosine coefficients is Σ gᵢ². Bound this by B. As before,
the task is exact detection against silence under pointwise error δ ≥ 0.

### Sharp capacity when frequencies can be designed

For n ≥ 1 there exists a choice of gains, frequencies in (1,3/2) and
a finite fixed sampling schedule guaranteeing detection **if and only if**

    n (2δ)² < B.

Necessity holds for every frequency choice even with the whole trace.
Activate only mode i. If gᵢ ≤ 2δ the half-signal trace is compatible
with both hypotheses. Thus every gain must strictly exceed 2δ.

For sufficiency choose equal gains √(B/n). Pick an integer b ≥ 3 so
√(B/n) cos(π/b) > 2δ. Set xᵢ = 1 + b^(−i−1) for i = 0,…,n−1.
Sample at q = 2j for all j from 0 through bⁿ−1. For any phases,
some j makes every xᵢj agree with pᵢ modulo one to within 1/(2b).
Indeed, set the base-b digits of j from least to most significant.
At step i the next digit gives b equally spaced choices for j/b^(i+1)
modulo one. Pick the closest to pᵢ. Subsequent digits contribute only
integers to this and earlier phases. At this time the sum is at least
√(B/n) cos(π/b) Σ rᵢ > 2δ since Σ rᵢ ≥ 1. No knowledge of the phases
is needed to run the whole schedule.

With B = 1 and δ = 1/4 this permits exactly three modes at most.
Base eight gives a concrete 512-time schedule for three modes, with
no claim of minimum length. Four fail even at equality. The number
three comes from the chosen gain and error units. It gives no reason
to identify the modes with three spatial dimensions. The construction
also pays for closely spaced frequencies and a long observation window.

### An entire subspace can remain silent

For countably many modes with finite squared gain and positive δ,
choose a finite core leaving squared gain below δ² outside it.
Cauchy–Schwarz bounds the absolute output of **every** unit mixture
supported outside the core by the square root of that tail budget,
uniformly in time and phase. The zero trace itself is admissible.
This extends from finite support to square-summable amplitudes by
absolute convergence. The same conclusion holds for any fixed finite
bank of such readouts by taking the union of their cores.

This is stronger than finding a different hidden vector for each
sampling plan. A single infinite-dimensional subspace works for every
plan, provided each mode stays in its rotation plane. A time-varying
sensor that can select each mode at unit gain has no square-summable
uniform envelope. Dynamics that mix hidden modes into the observed
core also require a different analysis.

[Lean](ObserverGain.lean) checks the finite gain obstruction, existence
of a finite core and the uniform bound on finite mixtures.
[Tests](test_observer_gain.py) exercise digit selection, endpoint
ambiguity and a geometric tail. The general constructive schedule,
infinite-series extension and multiple-sensor argument are written proofs.

## Which reversible motions can expose hidden states?

The independent rotation planes above are sufficient for uniform silence.
They are not required. The obstruction extends to any **commuting family
of orthogonal updates** on an infinite-dimensional real Hilbert space.
This includes the full two-sided orbit of a single orthogonal operator.
It assumes fixed bounded linear sensors, with a positive pointwise error
allowance δ on each, and the full unit sphere as possible preparations.

**Claim.** For any finite bank of these sensors there is a closed
infinite-dimensional invariant subspace on which every unit state gives
absolute readings below δ for every finite word of updates and inverses.
One common zero transcript works for every such state, across all words.
This is a statement about distinguishability under allowed errors.
The actual clean readings need not vanish.

### Why commuting updates suffice

Generate the abelian group G including inverses. First split any
infinite-dimensional reducing subspace H into two nonzero orthogonal
reducing pieces. A reducing subspace here is closed and invariant
under every element of G. Restrict all operators to H.

* If some symmetric part A = (U + U⁻¹)/2 is nonscalar, split its
  spectrum at a point strictly between its spectral extremes. Both
  spectral subspaces are nonzero and every group element preserves them.
  This uses the [bounded self-adjoint spectral theorem, p. 41](https://people.math.osu.edu/costin.9/GeneratedByOneElementSeePage21.pdf#page=41).
  On a real space apply it after complexification. Spectral projections
  for real intervals preserve the real form by conjugation symmetry.
* Otherwise write U + U⁻¹ = 2aI for each U, with a depending on U.
  If all operators are scalar, split off any line. Else fix a nonscalar U.
  Then |a| < 1 since ‖(U−aI)x‖² = (1−a²)‖x‖². For another element V
  let b and c be the corresponding scalars for V and UV. Expanding
  UV + (UV)⁻¹ gives (U−aI)V = bU + (c−2ab)I. Since
  (U−aI)² = (a²−1)I, every V is in the span of I and U.
  Thus for any nonzero x the span of x and Ux is a nonzero reducing
  subspace of dimension at most two. Split off its orthogonal complement.

Keep an infinite-dimensional piece and set aside the other at every
step. Partition the resulting countable family of mutually orthogonal
nonzero pieces into N infinite groups. Their closed spans give N
pairwise orthogonal infinite-dimensional reducing subspaces.

Represent the sensors by vectors wⱼ and take Nδ² > Σⱼ ‖wⱼ‖².
If every block could produce a reading at least δ in magnitude, choose
one such evolved unit vector per block. They are orthonormal even if
the updates and sensors differ between blocks. Summing Bessel's
inequality over sensors contradicts the budget. This last step is
[formalized in Lean](ObserverReducing.lean) for supplied invariant
blocks. The spectral splitting and assembly are written proofs.

### An exact record can still be unstable

On square-summable sequences indexed by the integers let S shift one
place and read coordinate zero. The complete two-sided noiseless record
recovers every coordinate. For any integer M > δ⁻², group coordinates
in disjoint length-M blocks and take sequences constant on each block.
Every unit vector in that closed infinite-dimensional subspace has all
coordinates below δ in magnitude. Its entire record can be replaced
by zero. The block-constant example need not itself be shift invariant.
The theorem above also gives an invariant example.

### A reversible control that defeats uniform silence

Add one rotation of coordinates 0 and 1 through π√2, allowing both
generators and their inverses. Shift conjugation moves the rotation
to any adjacent pair. Powers approximate any angle because √2/2 is
irrational. To see density, two of sufficiently many multiples modulo
one fall in a common small interval. Their difference, with a choice
of sign, gives an arbitrarily small positive step whose multiples
approximate any desired turn.

For a unit vector, take a finite interval containing zero and almost
all squared norm. Successive adjacent plane rotations combine that
mass into coordinate zero. Approximate each of the finitely many
rotations closely enough to make the reading arbitrarily close to one.
Consequently for δ < 1/2 every unit vector eventually forces a reading
above δ in magnitude under a single predetermined protocol. Enumerate
all finite words, read after each, and undo it exactly before the next.
This assumes passive measurement and exact reversible control. The
readings carry bounded error. The controls do not.

There is no uniform finite deadline. Any finite prefix sees only
finitely many linear functionals and has a nonzero common kernel.
A silent state cannot be certified in finite time on the zero path.
Noncommutation alone is insufficient. Replacing the rotation by a
coordinate swap gives noncommuting permutations preserving peak size.

[Finite tests](test_observer_reducing.py) replay witness words and their
inverses on diffuse inputs and check the permutation control. These
tests use finite arrays. The density argument above establishes the
infinite-dimensional statement. Lean checks that approximating each unit
state by an effective sensor direction forces detection under bounded
error. These directions are the inverse words applied to the sensor
vector by orthogonality. A plane rotation can also be decomposed
into two line reflections. Lean checks norm preservation and involution
for a single hyperplane reflection.

## What active exploration costs

Grant the observer every linear probe u of Euclidean norm at most one
in d real dimensions. Each query returns a scalar within δ of u·x.
Distinguish x = 0 from every unit vector. Fix 0 < δ < 1/2.
This grants more freedom than rotating a fixed unit sensor. Counting
one scalar query ignores the cost of synthesizing that rotation.

**Even adaptive deterministic detection takes at least
exp(dδ²/2)/2 queries in the worst case.** Follow the all-zero path.
For a uniformly random sign vector s, independence gives

    E exp(a u·s) = Πᵢ cosh(a uᵢ) ≤ exp(a²/2).

The exponential bound on both signs gives
P(|u·s| ≥ a) ≤ 2 exp(−a²/2). With a = δ√d and fewer than the stated
number of queries, a union bound leaves some x = s/√d whose readings
can all be zero. Thus the path that certified silence also accepts
a unit vector. At d = 1024 and δ = 1/4 this lower bound exceeds
39 trillion queries. The earlier dimension bound of d still applies.

**Fixed schedules** admit the stronger lower bound exp(2dδ²)/2.
Use a = 2δ√d and share the midpoint transcript with silence. That
transcript depends on the completed schedule, so this improvement
does not follow for adaptive observers.

**Randomized observers.** Fix a single error rule before sampling the
observer's random seed. Return zero when |u·x| ≤ δ and the clean value
otherwise. For each seed, until the first nonzero reading the observer
follows its zero path. If at most k probes are used, the probability
over uniform signs of ever leaving that path is at most
2k exp(−dδ²/2). Average over seeds, then choose a fixed sign vector
with escape probability at most that average. For this input the
probability of declaring motion is at most the false-positive probability
on zero plus 2k exp(−dδ²/2). The hidden state is fixed before the seed.
Any fixed positive success gap therefore still costs exponentially
many probes. Independent random measurement errors are a different model.

**An exponential upper bound.** Take a maximal r-separated set of unit
directions with r = √(1−2δ). Disjoint open balls of radius r/2 fit
in the ball of radius 1+r/2, so at most (1+2/r)^d points suffice.
Maximality puts some direction within r of each unit state, giving
inner product at least 1−r²/2 > 2δ. Testing these directions guarantees
detection. Thus at fixed δ the optimal query count grows exponentially,
with a gap between the exponents.

The resource assumptions matter. The earlier 2n-sample oscillator rows
had norm √n. Dividing them by √n also divides the tolerable error by
√n. A nonlinear norm sensor could distinguish the two hypotheses in
one reading. Neither free gain nor a norm sensor is available here.

[Lean](ObserverSearch.lean) checks the sign moment bound and simultaneous
evasion for every finite collection below the stated threshold in
unnormalized sign coordinates. The decision-path reductions,
randomized averaging and covering argument are written proofs.

For probes themselves restricted to normalized sign vectors, an
[integer construction](observer_search.py) counts bad completions by
Hamming distance. If the sum of bad counts is smaller than the number
of candidates, one of the two next bits preserves this strict inequality
because both counts split additively. Repeating produces a witness
without enumerating the cube. Failure to certify is inconclusive.
[Tests](test_observer_search.py) compare counts against enumeration
through dimension ten and verify a witness against 256 seeded sign
probes in dimension 1024.

## When noise makes a weak signal easier to detect

Keep the question zero versus an arbitrary unit vector x in d dimensions.
A query chooses a vector u of norm at most one and returns **only** the bit

    1{u·x + Z > 1/2},     Z uniform on [−r,r].

Noise is fresh, independent and hidden on every query. At r = 0 take
Z = 0. Allow private randomness and adaptive directions, and require
both error probabilities at most 1/3 for every fixed input. Count the
worst-case number of scalar queries. For each fixed radius the orders are

| Uniform noise radius | Queries as d grows |
| --- | --- |
| 0 ≤ r < 1/2 | exp(Θ(d)) |
| r = 1/2 | Θ(√d) |
| r > 1/2 | Θ(d) |

This is a threshold effect in a specified detector. It requires bounded
uniform noise and a strict, fixed comparator. It does not establish an
advantage over clean real-valued readings. With adjustable thresholds
one could implement the same dither inside the observer.

### Below the threshold

Projections at most 1/2−r cannot fire. On the all-zero path use the
[sign bound](#what-active-exploration-costs) with a = (1/2−r)√d.
Averaging over random seeds gives an exponentially small escape
probability for some fixed signal unless exponentially many probes
are used. For the upper bound use a fixed sphere net guaranteeing a
projection at least 3/4. Two independent readings there miss with
probability at most 1/4. Silence never triggers.

### At the threshold

At r = 1/2 the firing probability is exactly max(u·x,0). For uniform
random signs s take u = s/√d. Write W = s·x. Symmetry gives mean
firing probability E|W|/(2√d). Expanding even moments gives E W² = 1
and E W⁴ ≤ 3. Since 4w²−w⁴ ≤ 4|w|, each independent trial fires with
probability at least 1/(8√d). Stop at the first hit. After k trials
the miss probability is at most exp(−k/(8√d)), with no false positives.

For the converse average over the 2d signed coordinate vectors. For any
one probe the sum of firing probabilities over these inputs is ‖u‖₁
≤ √d. Conditional on the seed, only the zero path matters up to the
first hit. Its k probes therefore give average first-hit probability
at most k/(2√d) by a union bound. The required success gap is at least
1/3, so k ≥ 2√d/3. Private randomness matters here. A deterministic
choice of directions needs at least d queries by the zero-path kernel
argument, and querying both signs of every coordinate twice suffices
since the miss probability is at most exp(−2‖x‖₁).

### Above the threshold

For r > 1/2 silence has rate p = (r−1/2)/(2r) in (0,1).
The signal rate is q(z) = clip(p + z/(2r), 0, 1) for z = u·x.
For |z| ≤ 1 its distance from p is at least c|z|, where
c = min(p,1−p,1/(2r)) > 0.

Choose independent random sign directions as above, but **repeat each
direction** before changing it. With probability at least 1/12,
|W| ≥ 1/√2. Indeed the contribution to E W² below this cutoff is at
most 1/2, and Cauchy–Schwarz bounds the rest by √(3 P(|W| ≥ 1/√2)).
Thirty directions miss this event with probability below 1/6. Estimate
each rate within c/(3√(2d)) using O(d) repeats. The variance is at most
1/(4 times the repeat count), so Chebyshev and a union bound make the
chance of any bad estimate below 1/6. Declare motion if any estimated
rate differs from p by more than c/(2√(2d)). This proves the upper bound.

For an adaptive lower bound write P for the null transcript law including
the private seed. Some coordinate i has E_P Σₜ uₜᵢ² ≤ k/d. Compare P to
input eᵢ, first stopping the comparison **before** the running coordinate
sum would exceed η > 0. After that point use null bits in the comparison
law Q. Under P the probability of stopping is at most k/(dη).

Let L be the likelihood ratio Q/P. For each active step the conditional
second moment under P of the likelihood multiplier is

    q²/p + (1−q)²/(1−p) = 1 + (q−p)²/(p(1−p)) ≤ exp(C uₜᵢ²),

where C = 1/(4r²p(1−p)). Thus the squared running likelihood times
exp(−C times the accumulated active sum) has nonincreasing expectation,
giving E_P L² ≤ exp(Cη). Cauchy–Schwarz bounds the probability difference
of any event by b = √(exp(Cη)−1). The actual signal and Q agree until
stopping, which under Q has probability at most k/(dη)+b. The total
success gap is therefore at most k/(dη)+2b. Fix η small enough that
2b < 1/6. Achieving a gap of 1/3 requires k ≥ dη/6.

[Lean](ObserverEdge.lean) checks the sign moments, absolute-moment bound
and signed-coordinate inequality. The decision and probability reductions
are written proofs. [Rational tests](test_observer_edge.py) check the
threshold law, moment examples, likelihood identity and a control where
forgetting the probe polarity erases the one-bit rate difference.

## How precise must the noise calibration be?

Keep the preceding one-bit model and let the known radius r vary with d.
Let K be the minimum worst-case number of queries with both errors ≤ 1/3.
The constants below are uniform in r, for d ≥ 6. The square-root cost
persists **exactly when |r−1/2| = O(1/√d)** along a sequence of dimensions.
The penalties on opposite sides differ substantially.

### Undershoot and the mass of a spherical cap

For 0 ≤ r ≤ 1/2 write b = 1/2−r and w = 1/(√d + db). Then

    K = Θ(1 / [√d w (1−b²)^((d−3)/2) min(1,w/(2r))]).

Interpret the minimum as one at r = 0. To prove this, take a uniform
unit direction and let Z be its projection onto a fixed unit vector.
Let P be the mean firing probability. For r > 0 this is the expectation
of min(1,(Z−b)₊/(2r)). At zero radius use the strict upper tail.
Independent uniform directions detect with miss probability (1−P)^k.
Conversely, average a uniform hidden unit vector against the zero path
of any observer. Each direction of norm at most one has average hit
probability ≤ P by rotational symmetry and the nonnegative threshold gap.
The probability of a first hit by k is at most kP, even after averaging
the private seed. Thus 1/(3P) ≤ K ≤ ceil(log(3)/P).

For completeness the projection density on (−1,1) is proportional to
(1−z²)^m with m = (d−3)/2. Slicing the sphere at z gives radius
√(1−z²), surface factor radius^(d−2) and meridian stretch 1/radius.
The normalizing constant is Θ(√d). Integrate over |z| ≤ 1/√d for a
lower bound on the unnormalized mass and use exp(−mz²) for the upper.

At z = b + wt, divide the density by its value at b. The ratio is
(1−(2bwt+w²t²)/(1−b²))^m. On 1/4 ≤ t ≤ 1/2 it is bounded below
by an absolute positive constant, since the subtracted quantity is
at most 5/(3d). For t ≥ 1 within the support it is at most exp(−t/16).
Indeed either b√d ≥ 1 and dbw ≥ 1/2, or dw² ≥ 1/4, and m ≥ d/4.
The firing probability there is bounded above by
(1+t) min(1,w/(2r)) and on the lower interval is at least one quarter
of that minimum. Integrating with dz = w dt proves the formula.
For b ≤ 1/4 this simplifies to

    K = Θ(√d (1+b√d)² (1−b²)^(-(d−3)/2)).

### Overshoot and background fluctuations

For r ≥ 1/2 the uniform result is

    K = Θ(r√d + d(r²−1/4)).

To see the first lower bound, couple null and signal using identical
uniform draws up to the first differing answer. On the null path each
query has disagreement probability at most |u·x|/(2r). Averaging x
over coordinate vectors gives at most 1/(2r√d) per query. The second
lower bound for r > 1/2 uses the preceding stopped-likelihood proof
with C = 1/(r²−1/4) and η = log(1+1/144)/C.

For the upper bound use random sign directions as before. With probability
at least 1/24 the projection is at least 1/√(2d) by symmetry. Its rate
then exceeds or equals p+h, with h = 1/(2r√(2d)). Test a constant number
of independent directions (60 suffice), repeating each and comparing its
empirical rate to p+h/2. Under the null the one-direction error is at
most 4p/(Nh²) for N repeats. At rate q ≥ p+h it is at most
q/[N(q−p−h/2)²] ≤ 4(p+h)/(Nh²). Take N = ceil(1440(p+h)/h²).
The union of null errors has probability at most 1/6, and the chance
of missing all favorable directions is below 1/6. Since
p/h² = 4dr(r−1/2), the stated order follows. No tuning of sample
directions to the unknown input is required.

### A finite check

For d = 257, the independent uniform direction strategy with no false
positives needs 1602, 186 and 44 trials respectively at radii 3/8,
7/16 and 1/2 to get miss probability ≤ 1/3. These are exact cutoffs
for this strategy. They are not claims of optimal finite constants.
The [calculator](observer_calibration.py) integrates the polynomial
density exactly in odd dimensions. Its general trial display uses logs.
[Tests](test_observer_calibration.py) verify both sides of the three
cutoffs with rational powers. At d = 3 the density is flat and every
radius from zero through 1/2 gives the same mean hit rate of 1/4.

[Lean](ObserverCalibration.lean) verifies the clipped likelihood bound,
positive response and variance comparison. The uniform query bounds,
projection integration estimates and critical window are written proofs.

## Can the flat response identify the hidden dimension?

[Two coupled readout models](HOPF_OBSERVER.md) give identical public
answers to every adaptive question about the three coordinates. One
has an extra reversible phase circle over every record. In this model
the flat response identifies a feature of the measurement interface.
