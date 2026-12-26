# A noisy clock still needs all its observable phases

Consider a clock that advances by one modulo M ≥ 2. At phase j a sensor
draws a symbol from a finite alphabet with law μⱼ. Draws are independent
conditional on the starting phase. The cyclic list of laws has least period
M. Individual phases may have identical laws.

**Claim.** As the record length grows, its total variation distance from
every autonomous generator with fewer than M states tends to one,
uniformly over generators and initial laws, at least exponentially fast
in record length for each fixed sensor. The candidate can be redesigned
for each horizon. It uses the same joint output and state transition
kernel at every step within that horizon, as in [Phase Run](PHASE_RUN.md).

The converse is immediate. M states emit the required laws and advance
deterministically. If the sensor laws repeat after a proper divisor of M,
apply both statements to their least period, reducing the initial phase
modulo that period. A constant sensor law needs just one state.

## A test using disjoint blocks

Let δ be the minimum sup norm distance between distinct rotations of
the array of symbol probabilities. Least period M gives δ > 0.
Take a block of cM+1 readings. Ignore the last reading and estimate
the array by the symbol frequencies at each residue modulo M. Choose
the closest rotation. If every coordinate error is below δ/2, the
starting phase is unique. Each frequency has variance at most 1/(4c).
Chebyshev and a union bound give error at most M times the alphabet
size divided by cδ². Choose c so this is at most 1/(4(M+1)).

The extra reading advances the next block's starting phase by one.
A trial accepts if M+1 successive decoded blocks form a legal clock run.
Under the target, conditional on any previous trial outcomes, acceptance
has probability at least 3/4 by a union bound, uniform over starting phase.

Under the candidate, summing over internal paths of a block gives a fixed
kernel emitting the decoded label and the final state. Fresh independent
tie breaking is permitted. The same r states suffice at block boundaries.
Given previous outcomes the initial state has some posterior law, and
[Phase Run](PHASE_RUN.md) bounds acceptance by 1/4 for every such law.
The decoder is a test applied equally to both records. It supplies no
feedback to either generator.

## Why repetition works

Suppose the conditional success probabilities are bounded below by a
for the target and above by b for the candidate. For n trials and any
threshold k the difference of the probabilities of at least k passes is
at least

    Pr[Bin(n,a) ≥ k] − Pr[Bin(n,b) ≥ k].

Induct on remaining trials. The reference coin's expected terminal
reward increases with the number of successes already earned for any
increasing reward. Thus replacing each conditional pass probability in
turn by its reference bound gives the inequality. Impossible histories
can be assigned any probabilities satisfying the bounds. This argument
allows dependence between trials. Total variation dominates the gap
even with randomised decoding since the acceptance probability given
each raw record lies in [0,1].

For a = 3/4 and b = 1/4, use a strict majority. Under the low coin,
3 raised to the success count has expectation (3/2)^n. Markov's inequality
bounds the probability of at least n/2 successes by (√3/2)^n. Apply the
same argument to failures under the high coin. Thus TV is at least
1 − 2(√3/2)^n with n = floor(length / ((M+1)(cM+1))). Discard unused
readings. No uniform rate over arbitrarily weak sensors is claimed.

## Binary example

Repeat 01111 and flip each bit independently. For ten trials the following
are lower bounds against **every** generator with at most four states.
The certificates use exact fractions rounded down.

| Flip probability | Copies c | Bits | Required passes | TV lower bound |
|---:|---:|---:|---:|---:|
| 10% | 3 | 960 | 6 | 0.96768 |
| 25% | 9 | 2,760 | 6 | 0.93155 |
| 40% | 55 | 16,560 | 5 | 0.88129 |

Guess the residue with the fewest ones, breaking ties uniformly, then
negate it modulo M to obtain the starting phase. The true zero residue
has a Bin(c,flip) count and the others independently have Bin(c,1−flip)
counts. Summing over the true count and number of ties gives probability
d of a correct phase. Every wrong offset has probability (1−d)/(M−1).
A trial passes precisely when all offsets agree, including a common
wrong offset. Hence use a = d^(M+1) + (M−1)((1−d)/(M−1))^(M+1)
and b = 1/4 in the binomial comparison. At 50% flips the observed
process is an independent fair coin and the memory requirement vanishes.

The result concerns persistent phase under observation noise. Random
slips of the clock itself, an external time signal, and the origin of the
update order are separate questions.

[Lean](NoisyRun.lean) verifies the adaptive comparison for monotone rewards
using a recursive coin law. [Audit](check-noisy-run.sh). The sensor reduction,
rate and interpretation as total variation are paper arguments.
[Exact computation](noisy_run.py) and [tests](test_noisy_run.py) include
exhaustive small raw records, adaptive trials, endpoints and all table entries.

[Resetting clocks](RESET_RUN.md) treats independent uniform phase redraws within the clock itself.
