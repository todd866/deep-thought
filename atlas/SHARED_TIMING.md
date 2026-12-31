# A clock that acquires a shared sense of timing

[Lean lemmas](SharedTiming.lean) · [Exact checks](check_shared_timing.py) · [Reproduce](#reproduce)

Two banks of switches decide which past events matter. One bank
controls how a stream of thermal digits passes through a delay line.
The other decides which events to use when reading the stream.
Neither gets a signal saying the settings agree. A motor lifts a
weight when the stream is useful. Running out of energy exposes the
switches to change.

The simplest possible solution is allowed. Ignore the past altogether.
This shortcut has the longest mean lifetime of any individual setting.
Yet **almost all the operating time can belong to complicated rules
that use the past**. There are many more ways to agree on those rules.
The machine has to survive long enough for that advantage to matter.

Here is the fraction of writes at which a shared, nonempty memory
rule has finished warming up. The two columns change only the maximum
height L of the weight, measured in energy gaps.

| Available lags m | L = 3m | L = 4m |
|---:|---:|---:|
| 8 | 29.76% | 69.93% |
| 16 | 17.35% | 86.49% |
| 32 | 5.23% | 98.09% |
| 64 | 0.45% | 99.974% |
| 128 | 0.0040% | 99.999997% |

The entries are rounded from exact stationary calculations. They
describe long runs at each size. A random start can take exponentially
many writes to find even the first agreement.

## What the rule does

Each forward motor step runs a reversible shift register one step
using the selected rule. A backward step undoes one step. Start every
register with independent fair bits. No particular period is specified.

With L = 4m, as m grows, a write sampled from the stationary regime
has the following properties jointly with probability tending to one.

* The banks agree on a rule that uses about half the available lags.
  Its oldest tap lies within a bounded number of lags of the far end
  with arbitrarily high confidence.
* The clock's actual orbit under that rule has more than
  2^(√(m+1)/10) distinct states. It completes at least one net cycle
  before the switches change again.
* The long-run signed motor rate tends to 9/130 steps per write.
  Give the reader an independent replay with exactly the same colour
  statistics, and the rate tends to zero at the same storage setting.

The rate claim is a time average. At m = 64 the two rates are about
0.06921 and 9.80 × 10⁻¹⁷. Both devices transfer one quarter of an energy
gap on average per write from the preparation bath to the colder bath.

The [previous maintenance example](MEMORY_UPKEEP.md) specified the
useful delay. Here both sides can rewire, the receiver may include
the current event, and the sender may bypass the delay. The clock
hardware, available lags, hot and cold supplies, ordered encounters
and response to unpaid upkeep are still built in. The change is that
the operating rule and the period it induces can be selected in use.

## The device

One write is one update. There is no thinning of contacts in this
version. All spare wires, labels and initial registers are independent
unless a relation is specified. Work with integers m,L ≥ 1.

The encoder has switches A₁,…,Aₘ and depth D equal to its last
nonzero index, or zero. The reader has switches B₀,…,Bₘ, including
the present. Each write brings independent fair colours b and b′.
The reader receives r = b. In the replay control it receives r = b′.
Keep the unused colour wire. A recent-history register W contains
the previous m reader colours, newest first.

Prepare an independent digit d by the [two exchanges](FIVE_WIRE_RELAY.md#how-the-observations-form).
Start with a fair digit and independent equal-gap hot and cold bits
of excitation probabilities 2/5 and 1/15. Exchange (1,1,0) with
(0,0,1) in digit, hot, cold order. With probability 75/88 repeat with
a new pair, retaining the label. Each exchange sends a digit probability
q to 1/25 + 44q/75. The result after mixing the one- and two-exchange
cases has probability 1/4 of being one.

Use D of the m delay cells P. For D > 0 emit z = P_D and set

    P′₁ = d XOR (A_D b)
    P′ⱼ = P_(j−1) XOR (A_(D+1−j) b),   2 ≤ j ≤ D.

Other cells hold. For D = 0 emit z = d. The motor sees

    x = z XOR (B₀ r) XOR Σⱼ Bⱼ Wⱼ,     1 ≤ j ≤ m,

with binary addition. Shift r into W and retain its oldest cell on
the outgoing wire. The one actual colour b can control many gates
before it enters W. There is no second copy of the history.

Give the weight height n in 0,…,L. Use a separate fresh hot bit h
of excitation probability 2/5 and choose one of two contacts.

* With probability 3/4 the motor exchanges (n,0,1) and (n+1,1,0)
  in height, x, h, for each n < L. Advance the clock on a rise and
  reverse it on a fall.
* With probability 1/4 maintenance exchanges (n,1) and (n+1,0) in
  height, h for each n < L. At the unmatched state (0,0), swap W
  and P with independent fair spare words and flip **one** uniformly
  chosen switch among the 2m+1. This ends the episode.

Other unmatched states hold. The clock is a separate register with
m+1 cells. For a forward step use

    T_A(y₀,…,yₘ) = (y₁,…,yₘ, y₀ XOR Σⱼ Aⱼ yⱼ),   1 ≤ j ≤ m.

On a match the feedback uses the same function as the reader. The
clock never controls the selector. Switching programmes leaves its
state in place. Signed steps count progress in the current programme.
A full period concerns the actual register while its programme holds.

### Reverse and energy accounting

Retain the contact, repeat and switch labels, outgoing cells, bath
bits and spare banks. The maintenance exchange is an involution.
At its unmatched bottom it restores the old settings and words on
a second application with the same switch address. On the motor route,
undo the exchange and clock motion. The shifted W and its displaced
cell give r and the old W, so the two original colours and z can be
recovered. Undo each tap using b, returning the delay cells and d.
Undo the thermal exchanges in reverse order. No test for agreement
or deletion of a failed setting is needed.

Only height and bath excitations carry energy. The contacts conserve
n+h and preparation conserves hot plus cold energy. The net number
of preparation transfers is the initial digit minus the final digit.
Its mean is 1/4. The separate hot bits have zero net mean energy
change in stationarity because height is bounded. The motor circulates
energy through maintenance. Signed steps are not accumulated useful work.

For equal gaps ε and Gibbs reservoirs the hot and cold inverse
temperatures times ε are log(3/2) and log(14). The mean reservoir
entropy flow is therefore k_B log(28/3)/4 per write. At L = 4m this
amounts in the limit to (65/18) k_B log(28/3) per net motor step in
the shared case. This ledger excludes fabrication, control, storage
and restoring the output tapes. The number of wires and contacts per
write can grow with m. There is no claim of cost-free erasure.
If both preparation baths instead have excitation probability 2/5,
the digit stays fair and the signed current vanishes.

## Why one relationship matters

Freeze a pair of settings temporarily, starting with fresh W,P.
Imagine continuing it forever, even after an unpaid contact. In this
auxiliary run the first D exposed bits each contain a distinct
initial fair delay cell. Conditional on every colour and prepared
digit, those D motor bits are independent and fair.

At every later write t,

    zₜ = d_(t−D) XOR Σⱼ Aⱼ b_(t−j).

When the histories are shared, xₜ equals the delayed digit precisely
as a rule when B₀ = 0 and every Bⱼ = Aⱼ. Call this a match. Otherwise
there is a nonzero finite parity filter on the fair colour stream,
with the initial W providing independent fictitious past colours.
Any finite consecutive set of filter outputs has full row rank.
Choose the newest nonzero lag. Its input in the last row is absent
from all earlier rows, and repeat backwards. Thus even conditional on
the prepared digits the later motor bits are independent and fair.
In replay, apply the same argument to either nonzero filter on the
two independent streams. Only the empty pair matches.

The real episode is this run stopped at the first unpaid attempt.
At a write that has been reached, the above fresh-bit law holds
given the settings, age, past motor inputs and ladder history.
Conditioning on all the hidden pipeline contents would be incorrect.
Stopping uses the reduced history and fresh contact variables alone.

For a mature shared rule with w nonzero taps, the joint law of z and
the w relevant past colours has mass

    2^(−w−1) [1 + (−1)^(z XOR parity(colours)) / 2].

Every proper marginal is uniform. During warm-up the motor inputs
are fair even conditional on all colours. Afterwards survival uses
only previously emitted digits and new contacts. Reaching a mature
write therefore preserves this formula conditional on the rule and
age. It is a relationship of order w+1 built from independent inputs.

A deterministic reader that must answer that fixed parity query on
all subsequent inputs needs at least 2^D states. Feed D zero colours
in the future. Its next D answers recover the last D colours, from
newest to oldest by reading the answers backwards, since A_D = 1.
This lower bound concerns the selected rule. A device performing a
different task could take the empty shortcut.

## Exact time fractions

Write u,d for the probabilities of upward and downward proposals
(in this section d denotes a rate), and s = 3/20 for the unpaid
attempt at zero. It is already included in the downward proposals.

| Motor input | u | d | u/d |
|---|---:|---:|---:|
| Fair | 1/4 | 3/8 | 2/3 |
| Matched and mature | 13/40 | 21/80 | ρ = 26/21 |

The rates follow by adding the two contact routes. An episode has
finite mean at each size, since L+1 successive down-maintenance
attempts suffice from any state. The fair mean lifetime from zero is
T_bad = 20[1−(2/3)^(L+1)] < 20. For a mature match let Eᵢ denote
mean remaining writes at height i, including the failure write. Then

    s E₀ = Σ_{j=0}^L ρʲ
    Eᵢ − E_(i−1) = (80/21) Σ_{j=0}^{L−i} ρʲ,     1 ≤ i ≤ L.

Indeed the first-step equations for successive differences gᵢ =
Eᵢ − E_(i−1) give d gᵢ = 1 + u g_(i+1) with g_(L+1) = 0, and
s E₀ = 1 + u g₁. The same recursion gives the fair mean.
Summing the bounds gᵢ ≤ (80/21) s E₀ ρ^(−i) gives

    E₀ ≤ Eᵢ ≤ (17/5) E₀.

Let Q be the fair transition matrix with the unpaid attempt removed.
In units of 1/40, its up, down and holding weights are 10, 15, 15.
At zero replace the down weight by 9 extra holding units. At the top
the up weight holds. For a matching pair of depth D set

    S_D = (Q^D 1)₀,           A_D = (Q^D E)₀,
    T_D = A_D + Σ_{j=0}^{D−1} (Q^j 1)₀.

These are the chance to reach maturity, mean number of mature writes,
and total mean lifetime. A write is mature if its first D predecessors
in this episode are complete. The warm part is bounded by T_bad.
The empty pair has T₀ = E₀. It lasts at least as long in expectation
as any other individual pair. Couple the same hot bits and routes,
and use common uniform draws so the immediately biased motor digit
is never larger than the warm-up digit. Height order persists until
the lower device fails. This coupling compares the reduced laws.

At episode boundaries a fresh address flips one switch. The walk on
the (2m+1)-cube is irreducible and symmetric. Its empirical frequencies
are uniform even though the walk has period two. The chosen address
is independent of the episode length. After an edit the new words
are fresh and the weight is zero. Return cycles to any fixed pair at
these boundaries regenerate the selector and ladder. Taking expected
rewards per cycle divided by expected lengths gives time fractions.
The clock itself has no effect on those cycles.

There are N = 2·4^m pairs and M = 2^m matches, with multiplicities
c₀ = 1 and c_D = 2^(D−1) for 1 ≤ D ≤ m. Define

    Z = (N−M) T_bad + Σ_D c_D T_D
    f = (Σ_D c_D A_D) / Z,          f_memory = f − E₀/Z.

The table reports f_memory. The clock also runs during an empty
match, so its speed uses f. In replay take M = 1 and sum only over
D = 0. The mean episode duration is Z/N. With a uniform initial pair
the chance of encountering any shared match among the first H episodes
is at most H/2^(m+1), by a union bound. Taking a long-run limit before
increasing m matters.

## Where the storage threshold comes from

For L ≥ m the upper wall cannot affect the first D ≤ m writes from
zero. For smaller L clipping can only reduce survival. Put

    R = √(3/2),     λ = 3/8 + √(3/8),     g = √(3/32) / λ,
    θ = (9/40) / √(3/32).

The relevant tail is

    S_D = Θ(λ^D / (D+1)^(3/2))                 for L ≥ D.

Here are details of the estimate. Let Y be a lazy walk from zero with
up and down probabilities g and hold probability 3/(8λ). Write k for
the depth of its minimum, counting the initial zero, and j = Y_D+k
for its final height above the minimum. Reflect by keeping the walk
at zero on a downward attempt from the floor. The number of blocked
downward attempts is k. Comparing each step of the reflected walk
with Q gives exactly

    S_D = λ^D E[θ^k R^(−j)].

The weights of an up and a free down step are λg/R and λgR. A blocked
downward attempt has weight λgθ = 9/40 in addition to the plain hold.
This also follows from the recursion in the Lean file.

Write p_D(a) = Pr(Y_D = a). For k,j ≥ 0 the joint probability is

    Pr(k,j) = p_D(j+k) − p_D(j+k+2).

For endpoint j−k subtract the paths staying above −k from those
staying at or above it. Reflecting a path prefix at its first hit of
the forbidden level gives the displayed difference, including j = 0
by symmetry. Holds are unchanged by reflection.

Conditional on n non-holding steps the simple walk mass p(a) satisfies
p(a)−p(a+2) = 2(a+1)p(a)/(n+a+2) for a ≥ 0, by the binomial formula.
The central mass is O((n+1)^(−1/2)) and has matching lower order at
zero for even n by Stirling's bounds. The binomial step count has
mean 2gD and exponentially small probability of falling below gD.
Its even probability [1+(1−4g)^D]/2 is bounded away from zero.
Consequently the joint probability is at most
C(j+k+1)/(D+1)^(3/2), with matching lower order for j = k = 0.
Sum using θ < 1 and R > 1 to obtain the tail.

Since A_D lies between S_D E₀ and (17/5) S_D E₀, and 2λ > 1,

    Σ_{D≥1} c_D A_D = Θ(ρ^L (2λ)^m / (m+1)^(3/2))    for L ≥ m.

The same upper bound holds at smaller capacities. The last term
gives the lower bound. For the upper bound, depths above m/2 form
a geometric tail going backwards, and the first half is exponentially
smaller. The unmatched lifetimes contribute Θ(4^m) to Z. The warm
parts contribute O(2^m), and the empty contribution is negligible
beside the mature sum when L ≥ m.

With natural logs, define

    L*(m) = [m log(2/λ) + (3/2) log(m+1)] / log ρ
          ≈ 3.305 m + 7.023 log(m+1).

For L−L* tending to positive infinity, f_memory tends to one.
For L−L* tending to negative infinity it tends to zero. At bounded
distance from L* it stays away from both endpoints. This is an
asymptotic crossover of time fractions. No finite chain gets stuck.

At L = 4m the fraction tends to one because λρ⁴ > 2. Conditional on
mature nonempty agreement, m−D has a tight distribution. For any
fixed J the limiting upper tail beyond J is bounded by a constant
times (2λ)^(−J) by the same sum estimate. At depth D the first D−1
bits of A are uniform, since the durations depend only on D.
The tap count divided by m therefore tends in probability to 1/2.
In replay even the empty fraction tends to zero since ρ⁴ < 4.
With very large storage the empty pair can dominate replay too.
The distinction depends on the scaling of the store.

## How fast does the clock move?

Let ΔC count +1 or −1 on motor movements alone, and Δn be the
height change from either contact. Write U and V for the indicators
that an up and a down move respectively have room. Conditional on
the reduced past, the expected compensated step ΔC − (3/5)Δn is

* zero during fair operation,
* (3/100)U + (9/200)V during mature agreement.

These identities follow directly by adding the contact probabilities.
The height term telescopes and U+V ≥ 1. Thus the signed speed v obeys
(3/100) f ≤ v ≤ (3/40) f. A height difference alone would have
zero long-run rate in both machines.

An exact expression follows by instead compensating at 9/13 on
mature writes, giving expected step (9/130)V. Let e = Σ c_D S_D / Z
be the frequency of mature episode entries, and let h be the sum
of their entry heights per unit time. Each mature episode ends once
at zero, so the mature floor fraction is e/s and the mean net mature
height change per write is −h. Combining the two compensations gives

    v = (9/130)(f − e/s) − (6/65) h.

Here 0 ≤ h ≤ Le and e ≤ f/E₀. This proves the limiting speeds and
gives the finite calculation without simulating rare visits.

## Does the selected clock finish a cycle?

Take L = 4m. Sample a stationary write, including the state just
before that write. Use a clock initially independent and uniform.
Conditional on the whole path of the driving machine the clock
remains uniform at the sampled time, since the sampling and path
ignore the clock and every applied transformation is a permutation.

### A typical orbit is long

Put n = m+1 in this subsection only. First take A uniform over all m
bits. Over the two-element field the matrix of T_A is the transpose
of multiplication by X in the power basis modulo

    P(X) = Xⁿ + Σ_{j=1}^m Aⱼ Xʲ + 1.

For a positive integer k, the number of states fixed by its kth power
is 2^deg(gcd(P,Xᵏ−1)). Transposing preserves nullity. For multiplication,
the kernel consists of multiples of P/gcd(P,Xᵏ−1) modulo P, by
cancelling the common factor. This includes repeated roots.

For any monic divisor G of Xᵏ−1 of degree d ≤ n, at most 2^(n−d)
monic degree-n polynomials are multiples. There are 2^(n−1) possible
P. Group by the actual gcd and bound each group by the multiples.
Averaging the fixed-state fraction over A therefore gives at most
2^(1−n) times the number of monic divisors of Xᵏ−1 of degree ≤ n.

For 1 ≤ k ≤ floor(2^(√n/10)) let t = 2^(−1+1/√n) and r = ceil(√n/10).
For large n, t ≤ 0.6. Unique factorisation bounds that divisor count
by

    t^(−n) Π_Q (1−t^deg(Q))^(−1),

where Q runs over the distinct monic irreducible factors of Xᵏ−1.
Indeed a degree ≤ n divisor weighs at least tⁿ, and allowing all
multiplicities increases the sum. For degrees up to r the sum of
t^deg(Q) is at most r·2^(r/√n), since there are at most 2^j monic
polynomials of degree j. Above r it is at most k t^r = O(1).
Use −log(1−u) ≤ 2u on [0,0.6]. The base-two logarithm of the product
is at most 0.4√n for all sufficiently large n, because
2·2^0.1/(10 log 2) < 0.4. Also t^(−n) = 2^(n−√n).
A union bound over the stated k gives probability at most
2^(1−0.5√n) for an orbit this short.

To pass from uniform settings to the actual stationary law, at depth
D = m−j > 0 the uniform mask event has probability 2^(−j−1).
Conditioning costs at most a factor 2^(j+1), and the selected mask
law at that depth is exactly the conditional uniform law. First
restrict to j ≤ J fixed, then send J to infinity using tightness.
This proves the period claim without assuming uniformity across
depths.

### The operating lifetime is longer still

Let H = 100·2^(m+1). The probability that a stationary write is
immature or mismatched is 1−f. The probability that it is mature
and within H writes of the end of its episode is at most H e.
Each mature episode contributes at most H such positions. This
bound tends to zero since E₀ ≥ ρ^(4m)/s and ρ⁴ > 2.

Starting at a mature write, follow the compensated steps
Y = ΔC − (3/5)Δn for H writes. If the episode ends, use Y = 3/100
afterwards for this estimate only. The conditional means given the
reduced past are at least 3/100. The centred steps are bounded by
two and orthogonal across times by conditional expectation. Their
sum has variance at most 4H. The probability that the sum of Y is
less than H/50 is at most 40,000/H by Chebyshev's inequality.
No conditioning on future survival was used.

With probability tending to one the programme thus stays fixed and
net steps exceed 2^(m+1), since the height correction costs at most
3L/5. The orbit has at most 2^(m+1) states. Unit steps in either
direction visit every intervening net position. Consequently at
least one full circuit of the selected orbit is actually traversed.
The first register cell alone distinguishes the phases if observed
over m+1 successive net positions, which give the entire starting word.

## What is still supplied?

The preparation creates a bias. A reversible population of switches,
two finite queues, the motor and a vulnerability to unpaid maintenance
turn one shared sequence into a lasting programme. A long residence
time can favour rare agreements even though every setting is proposed
equally often in the long run. The controller is never rewarded for
long periods or given an error signal.

A different concentration of energy, a faster editing mechanism, a
different set of accessible programmes or charging for physical gate
delays could change the result. Large registers and the ability to
couple to many cells are supplied. The preparation does not construct
those registers. There is already an order of encounters. There is
also a time-asymmetric stream of fresh inputs. The result concerns a
clock and memory within that setting, and gives no derivation of
spacetime, universal computation or an absolute arrow of time.

## Reproduce

Use Python 3.10+ and a built Mathlib project.

    python3 -B atlas/check_shared_timing.py
    sh atlas/check-shared-timing.sh /path/to/mathlib4

The exact Python checks cover 139,776 register inversions, 1,360
finite filter tests and 4,064 fixed-point counts. They compare
the reflection sum with the killed walk through depth 10. For two
lags, all switch pairs and both colour routes, they propagate every
surviving state for 12 steps at capacity three, checking height
weights and clock rewards at each step. For one lag they independently
solve four full stationary driver chains at capacities one and two.
The passive clock register does not feed back, so its state is omitted
from those driver chains. The large tables use the renewal formulas.

The 18 Lean lemmas cover the delay and clock inverses, switch reversal,
contact rates, clock compensation and boundary accounting, the tilted
survival recursion and scalar margins. The stopping argument, survival
asymptotics, programme selection, period estimate and cycle probability
are written proofs. Lean 4.36.0, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. AI-assisted model and
verification. No empirical or priority claim.
