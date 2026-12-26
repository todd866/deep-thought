# How much memory keeps a clock running?

[Phase cost](PHASE_COST.md) asks how much memory preserves a shared phase
across one cut. Here the same machine must generate an entire clock record.
With 1,023 states for 1,024 phases, the best possible probability of getting
every increment right is 1/4 for one turn and 1/1,048,576 for ten turns.
Even a machine with perfectly uniform readings at every instant can fail this test.

## Model and exact result

The ideal record starts with a uniform label modulo M and advances by one
for t complete turns, giving 1+tM readings. M and t are positive integers.
A generator has r ≥ 1 states, an arbitrary
initial law and a fixed kernel K(s,z,u) jointly choosing a label z and the
next state u from state s. Each row sums to one. Randomness is fresh.
All persistent memory counts towards r. An external scheduler supplying
phase-dependent instructions would change the problem.

For 1 ≤ r ≤ M write M = kr+b with 0 ≤ b < r. Define

    D = (k^k)^(r−b) ((k+1)^(k+1))^b.

The maximum probability of all increments being legal is D^(−t).
The maximum overlap (one minus total variation distance) with the ideal
record is also D^(−t). For r ≥ M the ordinary deterministic cycle with
uniform starting point achieves one.

## Proof

Let v(z) be the largest probability of emitting z from any state.
A prescribed word has probability at most the product of its v values,
by conditioning on the first transition and inducting on the remaining word.
After any first label the required tail visits each phase t times. Summing
over the freely chosen first transition bounds success by (∏ v(z))^t,
even if the initial state is fixed. Overlap cannot exceed success because
the target puts all its mass on legal records.

Assign each label to a state attaining its maximum. Within a group of m
labels the maxima sum to at most one. AM–GM bounds their product by
1/m^m, with empty product one. The product of the denominators is smallest
for balanced groups. Indeed the successive differences of x log x, extended
by zero at zero, strictly increase. Moving one label from a larger group
to a smaller one decreases the sum whenever their sizes differ by at least
two. This gives D.

For equality group the labels by residue modulo r. Start each group with
probability equal to its size divided by M. Emit a uniformly random member
z of the current group and move to the group containing (z+1) mod M.
The first label is uniform. Its successor is therefore uniform too before
grouping, so the state law is stationary. Each legal word has mass
D^(−t)/M since each group of size m supplies m required choices per turn.
This is at most the ideal mass 1/M. Summing the minima gives equality.

## Consequences

Since m^m ≥ 4^(m−1) for m ≥ 1, each missing state costs at least a factor
of four per turn. Equality holds for r ≥ M/2 up to M, when every group has
size one or two. At fixed M any total variation tolerance below one eventually
requires all M states. A missing state need not mean a missing bit.

Even a binary record can expose the deficit. Take the repeating word 01111
with uniform phase. Each six-bit block reveals its starting phase by the
position of the first zero. Consecutive disjoint blocks advance one phase.
Grouping six steps of any binary generator into one transition and decoding
its block gives a fixed label kernel on the same states (use a fixed fallback
for invalid blocks). Six blocks cover one turn. Thus any four-state generator
is at least 3/4 away in total variation on 36 bits, since decoding cannot
increase that distance. Sharpness for binary generators remains open here.

The argument assumes a sequence of updates. It gives a memory constraint
on a clock and does not derive time or an energy cost from first principles.

## Verification

[Lean](PhaseRun.lean) checks the prescribed path and free first reading
bounds, rotation and repetition identities, group inequality, integer
penalty and combined product inequality for any assignment of labels to
states. Choose a maximising assignment to recover the cap bound.
The assembly into total variation, balancing, attaining construction and
binary corollary are paper arguments. Run the [audit](check-phase-run.sh).

[Four tests](test_phase_run.py) verify the [construction](phase_run.py)
through 13 phases and three turns, enumerate small group assignments,
check all three-label two-state kernels with probabilities in multiples
of 1/2 from each pure start and check the 1,024-phase examples.

[Noisy clocks](NOISY_RUN.md) extends this obstruction to sensors with overlapping output laws.
