# When a limit on synchronisation forces a clock

Keep the exact stationary N-bit law from [Lock Envelope](LOCK_ENVELOPE.md).
Assume N ≥ 2, a = Pr(1ᴺ) > 0 and b = Pr(01ᴺ⁻¹) > 0. Form the graph whose
edges are positive N-bit words from prefix to suffix of length N−1.
Use only incident vertices and assume the graph is strongly connected.
Otherwise balanced flow splits into separate components and no ergodic
source gives the entire law.

**Ergodic** means that one typical history realises the given frequencies.
**Mixing** additionally requires correlations of fixed events to vanish
at large separations. A measurable phase advancing by one modulo d > 1
prevents mixing.

Let C = N−1+ceil(a/b). The smallest possible maximum run of ones for an
ergodic source is C. For a mixing source the minimum is **C or C+1**.

* When a/b is nonintegral, C already permits mixing.
* When a/b is an integer m, replace the all-ones context by a chain
  enforcing exactly m extra ones at each visit. Compute the greatest
  common divisor d of the directed cycle lengths in this expanded graph.
  If d = 1, C permits mixing. If d > 1, every source at C carries an
  observable d-phase clock, and C+1 permits mixing.

These are existence and necessity statements. Allowing an additional
tick does not force an existing system to change how it behaves.

## Four ticks force a five-phase clock

For N = 3 take probabilities 2/5 for 111 and 1/5 each for 011, 110 and
101. Thus m = 2. Each zero is followed by at least two ones, and the
four-tick cap forces exactly four. The only stationary law is a uniformly
phased repetition of 01111.

Instead draw the number of ones after each zero independently from
3, 4, 5 with probabilities 1/4, 1/2, 1/4. Use the stationary origin, which
weights each cycle by its length before choosing an offset uniformly.
The mean is still four. Each cycle supplies one 011, 110 and 101, and on
average two 111 windows. Cycle lengths 4, 5 and 6 give mixing. Both laws
are ergodic and have exactly the same three-bit statistics.

## Construction with the prescribed flow

Write v = 1ᴺ⁻¹. Its non-loop entrance and exit have equal flow b by
balance. Remove its self-loop. Split each visit according to an integer
D ≥ 0 giving the number of extra ones. Let wᵢ be the frequency per tick
of visits with D = i. Require Σwᵢ = b and Σi wᵢ = a.

Replace v by stages v₀ through v_max, with entrance to v₀. At stage i
send wᵢ along the original exit and Σ_{j>i} wⱼ to the next stage, emitting
a one on that continuation. All other edges remain unchanged. Incoming
and outgoing flows balance stage by stage. The continuation edges total a,
so the projected N-bit probabilities and total mass are unchanged.
Normalising outgoing flow at each vertex gives a stationary Markov chain
with vertex masses equal to throughputs. The chain is irreducible since
every reachable stage can exit and the original graph was strongly
connected. Its two-sided path shift is invertible.

For nonintegral a/b use m = floor(a/b), with weights (m+1)b−a and a−mb
at m and m+1. Both are positive. Returning from the exit to v₀ along
the same path gives two closed walks differing by one tick. The chain
is aperiodic, hence mixing, and so is the visible process. For integral
m use wₘ = b to attain C. If needed, weights b/4, b/2, b/4 at m−1, m,
m+1 preserve both totals and give consecutive return lengths at C+1.

## Why no other memory can evade the clock at the integer cap

Every stationary source at the cap has well-defined visit frequencies.
No infinite run is possible. Each all-ones edge belongs to one visit,
so counting its position within that visit yields Σi wᵢ = a. At the
integer cap D ≤ m and the weighted mean equals m. Thus every shorter
visit has zero frequency and almost surely never occurs, by countable
union over times. The entire record follows the forced expanded graph
even if its generator has unbounded hidden memory.

Choose a root and label each vertex by path length from the root modulo d.
Appending a common path back proves this label independent of the path.
Each edge advances the label by one. The current vertex is observable
from the recent bits because the current run length distinguishes the
stages of v. Consequently the label is uniform by stationarity and returns
exactly at lags divisible by d. For d > 1 its zero-event has joint
probability 1/d at those lags instead of the mixing limit 1/d².

## Beyond bounded durations

The same construction characterises ergodic extensions of the full tail
sequence in [Lock Envelope](LOCK_ENVELOPE.md). In addition to its conditions
one needs lim rⱼ = 0. A positive limit would give an invariant permanently
locked component while b > 0. Conversely take wᵢ = b Pr(D=i) from the
tail construction there with no permanent mass. Countably many stages
are allowed. Their total throughput b+a is finite, so the explicit
stationary probability still exists. The irreducible stationary chain
is ergodic. Its graph period again decides whether mixing is possible,
since every allowed stage is identifiable in the two-sided record and
every edge of zero frequency is absent almost surely.

[Lean](LockMix.lean) checks saturation rigidity, the two weight identities,
consecutive return arithmetic and phase iteration. [Audit](check-lock-mix.sh).
[Tests](test_lock_mix.py) build expanded graphs for cyclic inputs through
length ten starting with zero, checking exact flows, caps and periods for
eligible N from two through six. The general graph and ergodicity arguments
are on paper.

[Writable capacity](LOCK_CAPACITY.md) gives a working code and the maximum entropy rate under the same duration cap and clip frequencies.
