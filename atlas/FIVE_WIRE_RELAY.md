# A rule learned by one clock selects the period of another

[Lean](FiveWireRelay.lean) · [Exact audit](check_five_wire_relay.py) · [Earlier wiring model](WIRE_SELECTION.md) · [Reproduce](#reproduce)

Two populations start with random connections. Each tries swapping two
addresses and keeps the swap if it improves or preserves agreement on
paired inputs. Neither checks a period. The first population learns one
of two rules. Both give its register a six-step return. **Which rule it
remembers changes the kind of clock the second population becomes.**

| First population's rule | Second population learns | Order of its register permutation |
|---|---|---:|
| Parity | One input bit, possibly inverted | 21 or 31 |
| Inverted parity | Parity, possibly inverted | 6 |

In each encounter the first population sends four fresh random bits and its
answer on them. Every four of the five wires look like independent fair
bits in either case. Each observation at the receiver uses just one
randomly chosen wire. Even the **joint distribution of four observations**
is identical. What matters is that many observations share the same
five-wire signal before a decision is made.

This is an existence result for a finite reversible machine. Coupling,
encounters, a shift register, a comparison circuit and fresh resources
are supplied. The population chooses the rules and their wiring during the run.
The order is measured in net heat transfers. An individual register can
have a shorter orbit.

## The guarantee and its cost

Run both devices together from any two permutations of 16 addresses.
They use the same update throughout. After 160,000 encounters, with
joint failure probability below **2 × 10⁻¹²**, all the following hold
for the next billion encounters.

* The sender keeps one of its two rules and the receiver keeps one
  specific rule of the corresponding kind in the table.
* Every address of each device changes destination in every consecutive
  window of 1,024 encounters.
* Each encounter transfers at least 31 net heat units per device.
  Hence the register can complete its full return in that encounter,
  counting net steps from its initial level.

The bound uses **32 million observations per device per encounter**.
This is a sufficient budget. We evaluated it by counting, without
simulating a billion encounters. Each observation needs four thermal
preparations and costs one unit of transferred heat on average.
We count the heat flow in the model. The storage, switching speed and
engineering cost of the apparatus remain separate questions.

## What each device does

A wiring is a permutation π on four-bit addresses. Its output F(x) is
the first bit of π(x). Eight addresses read zero and eight read one.
Let f(x) = (−1)^F(x). Every balanced rule occurs equally often under
uniform random wiring. No target rule is supplied to the comparator.

In each encounter choose a uniformly random pair of distinct addresses
and write τ for the transposition. On a fresh batch Z of pairs (X,Y),
score a rule by counting pairs with equal outputs. If F ∘ τ scores at
least as well as F, replace (π,Z) by (π ∘ τ, τZ), applying τ to **both**
words of every outgoing pair. Otherwise hold. All 120 proposals have
equal probability, including the 56 that preserve the rule.

The two scores on the rewritten state equal the original two scores
in the same order. The comparison is an involution, as proved for
[arbitrary batch sizes](WireSelection.lean). This use of spent observations
lets the machine retain information about the choice. The full device
can be run backwards with the retained wires and labels.

During preparation, before changing its wiring, the device uses the
current rule to advance a five-bit register on each forward unit
transfer, undo a step on each reverse transfer and hold otherwise.

    (a,b,c,d,e) ↦ (b,c,d,e, a XOR F(b,c,d,e))

A separate payload bit is toggled by the departing bit a on a forward
step. The inverse undoes this too. When the rule remains fixed, all
forward and reverse steps compose by net transfer. Reaching a given
net level is counted at its first passage, even if the current later
reverses.

## How the observations form

The source begins with independent biased bits. Single-site collisions
can change parity. Two-site collisions can change the individual bits
while preserving parity.

For each observation prepare four independent bits D using the
[two heat exchanges](CUBE_CURRENT.md#one-reversible-encounter) separately
on each. Each starts fair. A fresh hot bit and cold bit have excitation
probabilities 2/5 and 1/15. Exchange the states (1,1,0) and (0,0,1)
of (logical bit, hot, cold). Repeat with fresh bath bits with probability
75/88. Keep the label deciding repetition. Each resulting bit is one
with probability 1/4. Its net transfer J is its initial value minus its
value after preparation, with mean 1/4. Only the bath excitations carry
energy.

Now repeat a random choice on D with the following relative weights.

| Event | Weight | Operation |
|---|---:|---|
| Deliver | 100 | Stop mixing |
| Each of four positions | 1 | Flip that bit on a fair coin |
| Each of six unordered pairs | a | Flip both together on a fair coin |

At delivery take an independent uniform four-bit X and transform
(X,D) into (X,Y) with Y = X XOR D. This is a bijection. Both words
are separately uniform. All event labels and coins are independent
before use. Here a is a mixing weight, separate from the register bits.
The sender always uses a = 2500. The receiver chooses between 125 and
2500 as described below. We chose these weights to
separate two switching thresholds. No universality is assumed.

The calculation first allows arbitrary collision counts. The actual
finite version delivers by force if 16,384 choices have been used.
Retain the independent random labels, including unused ones. A common
uniform label set divisible by both totals, 854 and 15,104, works for
either mode. The same labels and the recovered old mode determine the
used prefix in reverse. The last section bounds the cost in probability
of truncating this prefix.

### Which relationship survives mixing?

For a subset S of the four positions, write χ_S(x) for the product of
the signs of its bits. At weight w = |S| the initial mean is 2^(−w).
A fair flip kills this mean if exactly one affected position is in S.
There are w such singletons and w(4−w) such pairs. For the untruncated
source the delivered mean satisfies the following first-event recursion.

    (104+6a) λ = 100 · 2^(−w) + [4+6a−w−a w(4−w)] λ
    λ_w(a) = 100 · 2^(−w) / [100 + w + a w(4−w)].

Thus the four-bit mean survives pair collisions, even though the
single-site events still attenuate it. The one-bit mean is more
sensitive to the mixing weight.

| Pair weight | One bit | Two bits | Three bits | Four bits |
|---:|---:|---:|---:|---:|
| 125 | 25/238 | 25/602 | 25/956 | 25/416 |
| 2500 | 50/7601 | 25/10102 | 25/15206 | 25/416 |

Let f̂(S) be the uniform mean of f(x)χ_S(x). Expanding f in these
orthogonal signs and averaging over X gives the correlation score

    R_a(f) = E[f(X) f(Y)] = Σ_S λ_|S|(a) f̂(S)².

The probability of agreement is (1+R)/2. Balance removes the constant
coefficient, and the remaining squared coefficients sum to one.
At 2500 the unique winning rules up to sign are four-bit parity.
At 125 a single bit gives the largest score. With a 50–50 mixture the
four-bit score still wins.

## A learned rule becomes a control signal

At the start of every encounter, draw an independent uniform four-bit
address U. Use the sender's old wiring to supply the five controls

    (U₁, U₂, U₃, U₄, F_sender(U)).

Each receiver observation independently chooses a uniform control
position with replacement. Zero selects weight 125, one selects 2500.
The receiver's learning rule sees the resulting address pairs. It
never computes the parity of the controls or consults a clock label.
No sender update depends on the receiver.

If the sender has learned parity XOR b, its control vector is uniform
over the sixteen words of parity b. Flipping an unobserved position
pairs the two laws. Thus any four or fewer controls have identical laws.
Even with repeated choices, any four prespecified observations touch
at most four positions. This also works for sequential choices based
only on those readings, by matching the unqueried positions on each
transcript. The assertion concerns fresh observations before comparison.
It excludes the receiver state, which can already contain earlier
decisions, and selection of probes by looking at the full batch.

| Number j of ones | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| b = 0, counts out of 16 | 1 | 0 | 10 | 0 | 5 | 0 |
| b = 1, counts out of 16 | 0 | 5 | 0 | 10 | 0 | 1 |

The first difference occurs at five observations. For example the
probability that five draws all select the high weight is 139/1250
for odd controls and 136/1250 for even controls. Even without access
to the weight labels, use the first sign of X XOR Y on each probe.
The odd-minus-even difference in the mean product of five such signs is

    (3/1250) [λ₁(2500) − λ₁(125)]⁵.

This follows by expanding the fifth power of the conditional mean,
since the first four moments of j/5 agree. The formula uses the
untruncated law. It remains nonzero with the cap because each endpoint
mean changes by at most twice the truncation probability.

Both branches allow identical receiver heat paths, by using the same
thermal inputs and repetition labels. The later mixing acts on
energy-degenerate bits. Collision work and timing are not equated
by this coupling.

### Order of operations and reversal

The old sender controls the receiver before the sender changes its
wiring. Use independent fresh labels for the two devices. Run the
receiver, then the sender. In reverse, undo the sender first, recover
the old controls from U and the old sender, then undo the receiver.
This is the controlled permutation `cascade` in the Lean file. For
each device undo the comparison first, recover the probes and invert
the preparation and register steps in reverse order. Retain spent bath
bits and all auxiliary labels. The probability law need not be invariant
under this permutation. Fresh biased inputs are part of the resource.

## Why the two histories separate

Conditional on j, each observation in the batch uses an independent
mixture. Its correlation score is

    Rⱼ = [(5−j) R₁₂₅ + j R₂₅₀₀] / 5.

Consider a receiver that already follows a single input or parity.
For each, the table shows the best change in Rⱼ among proposals that
alter the rule. Values are rounded. The exact audit checks the signs
and the margin 1/500.

| j | From parity | From one input |
|---:|---:|---:|
| 0 | **+0.002824** | −0.019649 |
| 1 | −0.002639 | −0.015266 |
| 2 | −0.008102 | −0.010882 |
| 3 | −0.013565 | −0.006499 |
| 4 | −0.019029 | −0.002116 |
| 5 | −0.024492 | **+0.002267** |

Only a batch with all five controls zero opens an improving route out
of parity in the population score. Only five ones open one out of a single input. Even controls
allow the first event, odd controls the second. Each allowed extreme
occurs once in sixteen encounters on average. For a given learned
sender the reverse event is absent. The table explains the stability
of the endpoints. Reaching one from *every* wiring requires the
separate finite argument below.

One consequence is easy to miss. A receiver driven by even controls
settles on a single input even though the **pooled** distribution
strictly favours parity. A shared condition within each decision can
reverse the prediction from the mean score.

**Control experiments.** Redraw U independently for each observation
instead of once per encounter. Every balanced sender then selects
each weight with probability 1/2, independently across the probes,
even before it learns. The whole receiver process loses its dependence
on the sender when their initial states and random tapes are independent.
The mean score and thermal source stay the same.

A second change also breaks the argument. Send a fresh six-bit window
of the sender's shift, starting from a uniform five-bit seed. After
learning, these six bits have parity b. All-zero and all-one now
have the **same** parity. The even branch admits both escape events.
The odd branch admits neither. At intermediate fractions j/6, 1 ≤ j ≤ 5,
both installed rules resist every single improving swap. This control
concerns the signs of the exact score differences. The five-wire
finite-sample guarantee does not extend to it.

## From a selected rule to a period

For parity XOR b the XOR of every six consecutive departing bits is b.
Comparing consecutive windows shows that the register returns after six
net steps. The payload changes by XOR with b. Thus the same learned
distinction controls the local payload and the other machine.

The audit counts the following least periods over all 32 initial
registers. Inputs of F are numbered from b to e in the register diagram,
independently of the symbol b for the control parity.

| Rule | Least period × number of seeds | Permutation order |
|---|---|---:|
| Parity | 1 × 2, 3 × 6, 6 × 24 | 6 |
| Inverted parity | 2 × 2, 6 × 30 | 6 |
| First or fourth input, either sign | 1 × 1, 3 × 3, 7 × 7, 21 × 21 | 21 |
| Second or third input, either sign | 1 × 1, 31 × 31 | 31 |

A permutation's order is its first common return for every seed.
Lean checks the common returns and witnesses excluding the proper
divisors. The receiver's final choice within each class can depend
on its own history.

### The choice can arise from the same starting wiring

With uniform initial wiring, complementing the sender's output pairs
histories of equal probability. The comparisons and heat path agree
and the selected signs are exchanged. Conditional on the sender
reaching parity by its deadline, each sign occurs half the time.

There is a stronger comparison. Fix the **same** starting sender
permutation in both runs with output equal to its first input. Toggle
the second address bit in both members of every incoming sender pair
and in both addresses of every proposed sender exchange. The incoming
law is unchanged because X is uniform and X XOR Y stays fixed. The
initial output is invariant under this translation. Induction through
the comparisons shows that the two output tables remain translates
and the sender's scores and heat paths agree. Translation interchanges
the two signs of parity. Thus the very same initial connections can
lead to opposite signals. Keep the same initial receiver and use the
same independent receiver tape across runs. By the union bound the two
receivers reach different classes of periods with failure below
4 × 10⁻¹². This comparison does not require the sender registers
to follow the same trajectory.

## How the finite guarantee is checked

### 1. Count all possible rewiring moves

Use a profile p of four integers. Entry p_w is sixteen times the sum
of squared Walsh coefficients of weight w. Each is integral because
the unnormalised overlaps of two balanced sign rows are multiples of
four. The entries sum to sixteen. The score is p dotted with the
corresponding four eigenvalues, divided by sixteen.

The [exact audit](check_five_wire_relay.py) enumerates all 12,870
balanced rows and all 120 proposals per row. It checks the spectral
calculation independently by checking the renewal equation in the
sixteen displacement states and averaging the output products directly.
There are 37 profiles but **56 distinct combinations of profile and
neighbour histogram**. Treating each profile as one Markov state
could give an incorrect hitting probability. The bound below takes
the worst histogram of every row with that profile at every step.

The parity profile is (0,0,0,16) and the single-input profile is
(16,0,0,0). Their best rule-changing neighbours have profiles
(3,3,1,9) and (11,3,1,1) respectively, with 32 and 24 proposals.
These yield the gains above. At both targets, no proposal can change
the actual rule while staying within the target profile.

### 2. A conservative comparison process

Temporarily use the untruncated source. Given the past, the current
control count and the proposal, force acceptance when the population
correlation gain is at least g = 1/500. Force rejection when it is at
most −g. In between, allow either result, including choices depending
on the current history and batch. This auxiliary process can be
coupled to the actual one by overriding only wrong large-gap votes.
It is an analysis device. The implemented machine only counts matches.

For each profile p start V₀(p) at 10¹⁰ on the target, zero elsewhere.
For a row of profile p, count the 120 proposals crossed with the
sixteen possible control words. For the sender count sixteen copies
of the high weight. For each proposed profile q let L count the cases
forced to move there and U the cases allowed to move there. These
counts include multiplicities. Set

    d(q) = Vₜ(q) − Vₜ(p)
    contribution(q) = L d(q)  if d(q) ≥ 0,  otherwise U d(q)
    Vₜ₊₁(p) = Vₜ(p) + floor(min_histograms Σ_q contribution(q) / 1920).

The lower bound follows by induction. A move replaces the current
continuation value by the proposed one. The worst allowed decision
takes as few improvements and as many decreases as possible. Rounding
down preserves a lower bound even when the increment is negative.
After division by 10¹⁰ this bounds the probability of occupying the
target after t+1 encounters, uniformly over histories ending at p.
The strict endpoint margins make the target absorbing in this process.

| Device and source | Minimum V₂₀₀₀ / 10¹⁰ over starting profiles |
|---|---:|
| Sender, high weight | 0.9999999067 |
| Receiver, even controls | 0.6371967820 |
| Receiver, odd controls | 0.6497518365 |

Each is above half. Forty consecutive blocks give a miss probability
at most 2⁻⁴⁰ by conditioning at each block boundary. In the first
80,000 encounters the sender learns while the receiver is already
running. From then on the auxiliary sender retains its sign. Apply
the second bound to the next 80,000 encounters from whatever receiver
state has resulted. The deadlines are for the proof. The machine
never switches from training to use.

### 3. Couple back to the physical update

At any encounter before the coupled runs differ, condition on the
entire past, the current controls and the proposed exchange. The new
probes are independent under this conditioning. The same statement
holds at the receiver during the sender's initial learning window.
One can expose the choices first because the wiring comparisons do
not read the register or the heat path.

Orient a vote W toward the better rule. It is the difference of the
two agreement indicators. For a large gap its mean is at least
g/2 = 1/1000. A nonzero vote requires at least one of X,Y to hit one
of the two exchanged addresses. Each word is uniform, so its support
probability is at most 1/4. With z = 249/250, these two inequalities give

    E[z^W] ≤ 1 − 1/500000.

A wrong decision, including an adverse tie, requires a nonpositive
sum of votes. Markov's inequality applied to z raised to that sum
bounds the conditional probability by exp(−64) < 2⁻⁹⁰ at the stated
batch size. This is uniform over all histories, including states reached
by earlier sample-dependent selections. Until the first disagreement
the two processes use the very same draws. Summing the first-error
bounds therefore suffices. No conditioning on future success is needed.

One probe exhausts its finite label tape without delivery with
probability at most (15004/15104)¹⁶³⁸⁴ < 2⁻¹²⁸. Couple to the infinite
tape until this first exhaustion. For heat, each of 4m independent
preparations has J in {−1,0,1} with mean 1/4. Convexity on this
interval gives E[(3/4)^J] ≤ 31/32. A net total below 31 therefore
has probability at most (4/3)³⁰ (31/32)^(4m) < 2⁻⁹⁶.
Finally every address has seven same-output partners. A proposed
exchange with one of them always ties and is accepted. The conditional
probability of a change at that address is at least 7/120.

For B = 160,000, H = 10⁹ and m = 32,000,000, a union bound is

    2 · 2⁻⁴⁰ + 2(B+H)(2⁻⁹⁰ + m · 2⁻¹²⁸)
      + 2H · 2⁻⁹⁶ + 32H (113/120)¹⁰²⁴
      < 2 × 10⁻¹².

The estimate covers both devices and all overlapping turnover windows.
There is no assumption of independence between heat and learning.

## Reproduce

Run from the repository root with Python 3.10+ and a built project using
Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
python3 -B atlas/check_five_wire_relay.py
sh atlas/check-five-wire-relay.sh /path/to/mathlib4
```

The Python audit checks all finite scores, proposals, thresholds,
rounded probability recursions, seed counts and the final rational
budget. Lean checks 19 theorems on the hidden sign, moments, renewal
algebra, switching inequalities, recursion steps, voting and error
bounds, register returns and payload. The finite enumeration runs
in Python. The probabilistic coupling, derivation of the spectral
formula and assembly of the guarantee are given here in prose.
AI assisted the construction, derivations, code and exposition.
No priority or empirical claim is made.

A remembered rule now controls which later rule can persist in a
different population. The construction still prescribes what a
collision does, how a batch is grouped, how a rule acts on a register
and which resources arrive fresh. It does not derive an arrow of time
for the closed system or a physical clock rate in seconds.
