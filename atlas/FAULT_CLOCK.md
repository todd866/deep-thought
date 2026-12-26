# A sparse clock can supply the memory a learner lacks

In the [eventual memory problem](FAULT_STOP.md), the observer reads
one error sign at a time. Before each reading it can keep the current
hidden regime or draw a fresh independent one. The only other inputs
are independent private randomness and, when specified, timing cues.
The displayed answer is part of the state and can be revised.

**No autonomous finite-state reader can learn the answer on every
population, even in probability. Six states suffice for almost sure
stabilisation with a fixed, data-independent schedule whose special
cues have asymptotic density zero.** The schedule is computable and
nonperiodic. Its generator uses unbounded resources. The six states
count only the reader. No final stopping signal is provided.

## The autonomous obstruction

Take the two [finite populations](FAULT_STOP.md) A and B₁ at any
fixed d. They have the same number of latent labels, all with positive
weight, and both signs have positive probability under every label.
One fails forever and the other succeeds at some size.

Adjoin the current latent label to the autonomous reader's state. The
result is a finite Markov chain. The two chains have identical initial
support and directed edges. Each possible choice to stay or refresh,
each possible new label, sign and reader transition has the same support
on either side. This allows arbitrary fixed randomised transition rules.
Any finite clock or eventually periodic cue stream can be folded into
the state, including its transient prefix.

Choose a reachable closed communicating class and condition on following
one fixed positive-probability path into it. If error tends to zero then
conditional error also tends to zero on that event, under either law.
On A at least one state x has occupancy probability that does not tend
to zero, since the probabilities sum to one. On B some such state y
must display success. A fixed path from x to y within the class gives
positive c and fixed k with

    Pr_A(state at t+k = y) ≥ c Pr_A(state at t = x).

The left side must tend to zero on A. This contradicts the choice of x.
The argument permits time spent in a panel to depend on earlier signs.
A source of unbounded externally addressable panels or a stored
random seed with unbounded readable history would change the model.

## The statistic a tiny reader can recognise

Let Z be the bias of a fresh panel, so a minus sign occurs with
probability (1−Z)/2. Write uⱼ = E[(1−Z)^j]. By bounded convergence
uⱼ decreases to the zero-bias mass. By the [majority criterion](FAULT_EDGE.md)
and the fixed mean 1/50, failure is exactly zero-bias mass ≥ 2/3.
At equality a finite success would require all positive biases to be
one, contradicting the mean.

At stage j ≥ 1 use Mⱼ = j²(3·2^(j−1))^j independent trials. Each
trial contains j fresh panels of j readings each. A hit means all j²
readings in one trial are minus. Declare provisional failure if any
trial hits, otherwise provisional success. The exact expected hit count is

    Mⱼ (2^(−j) uⱼ)^j = j² (3uⱼ/2)^j.

On failure this is at least j², even on the boundary. Independence
bounds the probability of missing every hit by 1/(1+j²). On success,
eventually 3uⱼ/2 ≤ ρ for some fixed ρ < 1, so the probability of any
hit is at most j²ρ^j by the union bound. Both error tails are summable.
Almost surely only finitely many stages err. Holding the previous
answer between updates gives convergence on the full tick stream.

## Where the timing memory lives

The schedule marks the first reading of each stage, trial or panel,
using the coarsest applicable marker. Every other tick gets the same
ordinary symbol. Each marker starts a fresh regime. The reader retains
one display bit and one of three working states.

* Live means every sign in this trial so far is minus.
* Dead means a plus has occurred in this trial.
* Hit means an earlier trial in this stage was entirely minus.

At a new trial, live becomes hit, dead becomes live and hit persists.
At a new stage display success exactly if the old state was dead,
then start live. Process the incoming sign after this update. A plus
kills a live trial. This includes the last trial in the decision.
The initial display is arbitrary. No sign counter or stage index is
stored in the reader.

One reading in j is marked at stage j. Beyond stage J any prefix of
the remaining stream has at most one marker plus its length divided
by J, since successive markers are separated by at least J ticks.
Thus the density tends to zero. The schedule nevertheless carries
unbounded timing structure. A fixed periodic clock cannot replace it.
The price of this construction is j⁴(3·2^(j−1))^j readings at stage j.
No optimality of the state count or waiting time is claimed.

## Verification

[Lean](FaultClock.lean) checks nonvanishing occupancy, propagation,
the communicating-class contradiction and the no-hit bound.
[Audit](check-fault-clock.sh). The Markov reduction, schedule proof
and almost sure convergence are paper arguments. The [reader and
generator](fault_clock.py) are separate. [Tests](test_fault_clock.py)
enumerate three-trial sign traces up to twelve readings, check marker
counts and compare exact hit expectations including the boundary.

[Stationary clocks](FAULT_STATIONARY.md) remain insufficient even with unbounded internal memory and nonperiodic cues.
