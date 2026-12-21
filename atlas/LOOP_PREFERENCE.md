# What closing a loop can favour

Take binary phases s on vertices and binary labels x on edges. Give an
edge weight q+1 if the XOR of its two phases equals its label and weight
one otherwise, for natural q. The joint weight is the product of these
local three-variable factors. For an equilibrium interpretation at fixed
temperature T, a match lowers the energy by k_B T ln(q+1). This specifies
the interaction. It does not derive it from cosmology.

Sum over hidden phases. With free endpoints an open chain assigns every
length-n label string the same weight 2(q+2)^n. Closing the endpoints
into a ring gives each label string weight

    Z(x) = (q+2)^n + (−1)^(sum x) q^n.

Thus even parity has lower effective free energy for q > 0. For n ≥ 3
there can be a collective preference with no visible pairwise signal.
Summing over either value of any missing label cancels the parity term.
Every proper subset is uniform, by further summation. This statement
concerns visible labels alone. The hidden phases have local couplings.

The parity of all other labels predicts a missing label with probability

    (1 + (q/(q+2))^n) / 2.

This follows by normalizing the two weights. An independent record
drawn from another equilibrium sample gives one half, since both its
parity and the target are fair. Permuting labels within a sample would
preserve parity and would be the wrong control. At q = 8 the accuracies
for n = 3, 10 and 30 are 75.6000%, 55.3687% and 50.0619%.

A local interaction can favour a relationship of arbitrarily high order.
At fixed coupling its normalized strength falls exponentially with order.
One parity bias accounts for at most one bit of entropy deficit, however
large the ring. Correlation order alone therefore says little about the
amount of information retained.

## Scope of the interpretation

This is a static ensemble. The equations supply no process that forms
rings, no clock, no learned couplings, and no physical reader making use
of the predictive bit. There is no deduction of monotone information loss
or of increasing complexity. A test of adaptive organisation would have
to couple the retained relationship back into future interactions and
compare performance with independent records under the same resources.
A cosmological application would additionally need physically specified
degrees of freedom and an observable prediction.

Run atlas/check-loop-preference.sh for the Lean sums, cancellation,
strict preference and dilution inequality. Run python3 -B
atlas/check_loop_preference.py for direct enumeration of 65472 joint
configurations, every single-label omission, and independent record
controls. Free energy and probability interpretations are on paper.

## Which hidden phases are shared?

Keep the same n visible labels and repeat every local factor r times.
With shared phases all copies of an edge use the same two endpoint
phases. With separate phases each layer has its own ring of hidden
variables. Only the visible labels are common across layers. Both
models contain nr local factors. They have different state spaces.

Write w = (q+1)^r, A = (q+2)^n and B = q^n. The weights of an individual
even and odd word respectively are

* Shared phases give (w+1)^n ± (w−1)^n.
* Separate phases give (A ± B)^r.

In the first case multiply the local factors before summing over hidden
states. In the second case the hidden sums factorise given the labels.
Both weights depend only on parity, so every proper visible marginal
stays uniform. Predicting one missing bit from all others reaches 75%
exactly when the even weight is at least three times the odd weight.

For n ≥ 1, q ≥ 1 and r ≥ 1, Lean proves the following bounds.

* Shared phases require w−1 ≥ 2n. The condition w+1 ≥ 4n suffices.
* Separate phases require 3r ≥ A/B + 1. The condition r+1 ≥ A/B suffices.

Hence at fixed q the minimum r grows logarithmically in n with sharing
and exponentially without it. The bounds are exact integer inequalities.
The orders follow on taking logs or dividing by B. Gemini independently
checked the two expressions for the parity bias.

### Minimum repeats per edge for 75% prediction at q = 8

| Visible labels | Shared | Separate |
|---:|---:|---:|
| 3 | 1 | 1 |
| 10 | 2 | 6 |
| 30 | 3 | 444 |
| 50 | 3 | 38,488 |
| 100 | 3 | 2,696,595,204 |

The counts are thresholds for two specified equilibrium constructions.
Separate rings are summed out and a reader sees only the other labels.
These are not repeated independent measurements of the answer. Sharing
uses n hidden bits instead of nr and multiplies the energy gap per
shared bond by r. An experiment fixing total coupling per bond would
remove that gain from repeating identical factors. The result therefore
does not establish an advantage at equal thermodynamic cost. Nor does
the model explain why a system would organise itself into shared layers.

Run atlas/check-loop-sharing.sh for the seven Lean results. The mapping
from separate hidden layers to products of sums is the elementary
factorisation above. Run python3 -B atlas/check_loop_sharing.py for
direct enumeration through five labels and three layers. The threshold
check uses rational lower and upper bounds on the positive series for
atanh. It certifies both sides of the minimum by comparing r atanh(B/A)
with atanh(1/2), avoiding enormous integer powers at 100 labels.

## A local switch can favour sharing despite a penalty

Keep two binary phase rings and one visible label per edge. Each edge
has two match factors of weight w = q+1 and mismatch weight one. The
first factor always reads the first phase difference. A binary switch
routes the second factor to the same difference (shared, extra weight a)
or the second ring's difference (separate, extra weight b). All states
of both rings remain in the sum. Here a and b are positive integers.
When b > a, sharing costs an extra k_B T ln(b/a) per edge under the
Boltzmann interpretation. Switches are equilibrium variables. No
external rule picks the winning routing pattern.

Sum out the label. The edge contributes C = w²+1 when the factors
read equal differences and D = 2w otherwise, before the switch weight.
Write each second phase as its first phase XOR a relative phase.
The two differences agree precisely when the relative phase is constant
across the edge. Every relative configuration has the same 2^N choices
of the first ring. The reduced transfer matrix has a constant diagonal
and a constant off-diagonal. Its two eigenvalues for each routing are

| Routing | Sum mode | Difference mode |
|---|---:|---:|
| Shared | S = 2aC | 0 |
| Separate | T = b(C+D) | V = b(C−D) |
| Both summed | S+T | V |

For a ring of N edges, summing all switches except one, the probability
that the chosen edge shares is

    S (S+T)^(N−1) / ((S+T)^N + V^N).

The common multiplicity 2^N cancels. A free-ended chain sums only
the constant mode, giving S/(S+T). The ring correction favours the
all-separate configuration. Indeed, a single shared edge kills the
difference mode in the product. This separates the local statistical
preference for sharing from the global parity effect of closing a loop.

At q = 8, a = 2 and b = 3, sharing has a prior weight of 40% with
the match terms switched off. With them on, S = 328, T = 300, V = 192.

| Edges | Chance one specified edge shares |
|---:|---:|
| 1 | 40.000% |
| 2 | 47.765% |
| 3 | 50.778% |
| 4 | 51.777% |
| 10 | 52.229% |

One edge is a self-loop and two are parallel edges. The first ordinary
simple cycle is the triangle. Lean proves the strict majority exactly
for N ≥ 3 at these parameters. This is a finite crossover. At equal
switch weights and q positive it proves preference for every N ≥ 2.
When b/a ≥ 2C/(C+D) no length can give sharing a majority.

This calculation compares switches inside a common state space. It
does not imply consensus among switches, increasing complexity over
time, learning or a particular mechanism for cosmological structure.
There are no transition rates in this model. The physical meaning of
the switch energy and the two match factors would need independent
justification for a specific application.

Run atlas/check-loop-switch.sh for eleven Lean results on the local
sum, reduced transfer recursion and inequalities. The change of
variables, free-ended comparison and Boltzmann interpretation above
are paper arguments. Run python3 -B atlas/check_loop_switch.py to
enumerate the original two phase rings and visible labels, summing
switches by local multiplication for lengths 1 through 5 and four
parameter settings. Gemini independently checked the marginal formula.

## Can the switch use a past relationship?

This experiment changes the ensemble. Drive a single edge with four
independent fair binary endpoint phases. The two gradients disagree
when the XOR of all four phases is one. Call this conflict. The switch
equilibrates conditional on the four phases, with the label summed out,
then freezes. A new disturbance changes the phases. The switch routes
the next interaction using only its retained state. In the earlier ring
experiment all the variables were summed jointly.

The chance of sharing is p₀ = a/(a+b) when the gradients agree and
p₁ = aC/(aC+bD) when they conflict. For positive q, a and b, p₁ > p₀.
Whenever b > a and aC > bD, the route with lower conditional free
energy is separate on agreement and shared on conflict. The retained
switch is a noisy prediction of which route will be preferable next.

If the conflict reverses independently with probability f, its accuracy is

    1/2 + (p₁−p₀)(1−2f)/2.

An independent record from another trial is right half the time with
the same marginal switch frequencies. With independent flips of the
four phases replace 1−2f by the product of the four individual factors.
Any three endpoint phases alone are uninformative under this fair drive.
The physical switch couples through the local label and the two match
factors. The model supplies the coupling and the freeze step.

In Lean a table has rows for the retained switch and columns for current
conflict. The matched hit rate minus the shuffled rate is twice the
determinant divided by the squared total. Under successive binary
channels the unnormalised determinant multiplies by each determinant.
One fully randomising step destroys the advantage. A reversal can make
the unchanged rule harmful. The channel interpretation uses common
row sums at each step, so normalisation is independent of the input.

### A useful prediction need not earn its keep

Compare the mean conditional free energy of the retained route with
the better of always sharing and always separating. At each new phase
configuration the label can equilibrate with the chosen route fixed.
For agreement the two partition weights are bC and aC respectively,
in separate then shared order. For conflict they are bD and aC.
Use minus k_B T times their natural logarithms for the scores.
At q = 8 with one phase flipped with probability 1/10 we obtain

| a to b | Correct route | Reduction against best fixed route in k_B T |
|---|---:|---:|
| 1 to 2 | 64.46% | +0.07806 |
| 2 to 3 | 64.09% | −0.04266 |

The differences are conditional free-energy scores before charging for
writing, freezing, driving, reading or resetting. They establish neither
net work extraction nor thermodynamic efficiency. A controller may
change the interactions based on an earlier correlation and still lose
to a constant policy. The trial design tests memory use. It does not
explain the emergence of the controller or of its objective.

Run atlas/check-loop-memory.sh for ten results. In energyExample the
products of partition weights beat both fixed alternatives. In
accuracyCanMislead they fail to beat always sharing. These are exact
integer comparisons equivalent to comparing weighted log sums by
monotonicity. Run python3 -B atlas/check_loop_memory.py for direct
enumeration of phase quadruples and disturbances, checking the gain
formula, every omitted phase and the numerical log scores.

## Identical adjacent observations, different useful memory lifetimes

Keep the switch at q = 8, a = 1, b = 2. The initial conflict bit is fair.
Compare two drives. In the first, draw independently at each step whether
to flip the conflict bit, with flip probability 1/10. In the second,
draw that same rule once per run and apply it forever. Every adjacent
pair has probabilities (9,1,1,9)/20 in both ensembles, at every time.
These are ensemble probabilities. A single fixed-rule run is constant
or alternating. Three successive observations suffice to see the gap
in the laws. Two steps apart, the bit agrees with its earlier value
with probability 82% under fresh draws and 100% under a fixed rule.

Train once, freeze the route and score it at each later lag relative
to always sharing, the better constant route. Let A = ln 2, H = ln(41/18).
The separate-route joint masses at training are 59/177 for agreement
and 27/177 for conflict. At correlation c with the initial conflict they
become (43+16c)/177 and (43−16c)/177. Thus in units of k_B T the
mean conditional free-energy reduction is

    G(c) = D c − B
    D = 16(A+H)/177,   B = 43(H−A)/177.

Here D and B are score coefficients local to this section. With fresh
flips c = (4/5)^n. With a fixed rule c is 4/5 at odd lags and 1 at
even lags. The first gain is identical at about 0.078062.

| Lag | Fresh cumulative score | Fixed-rule cumulative score |
|---:|---:|---:|
| 6 | 0.214986 | 0.550614 |
| 7 | 0.212137 | 0.628676 |
| 8 | 0.203538 | 0.734152 |

With fresh flips the positive lags are exactly 1 through 6. Even if a
schedule skips any subset of lags in favour of always sharing, the
cumulative score stays below 0.215. This bound allows one choice per
lag predetermined by lag alone. It does not optimise over alternative
policies, observing fresh states, or retraining. With the fixed rule
every pair of later uses adds the same positive score.

For a stipulated one-time score charge of ln 2, the fixed rule crosses
the benchmark at lag eight. The fresh drive never does. This benchmark
is illustrative. The scores compare conditional equilibrium states on
successive tasks. Reusing one bit does not provide independent bits or
additive thermodynamic work. A physical ledger still needs a specified
cycle including the drive, switching, retention, readout and reset.
Gemini independently checked the numbers and flagged this distinction.

Run atlas/check-loop-persistence.sh for eleven Lean results, including
adjacent pair counts for the fixed rule, propagation for fresh draws,
the cutoff and cumulative bounds under rational coefficient intervals.
Run python3 -B atlas/check_loop_persistence.py for the rational log
enclosures, using the positive atanh series in check_loop_sharing.py,
and an independent enumeration of both distributions over eleven-bit
histories. The link from the log formulas to the intervals is checked
in Python. The Lean bounds hold throughout those intervals.
