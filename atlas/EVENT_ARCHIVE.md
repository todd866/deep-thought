# A reversible clock can use the order of its own rewiring

[Lean proof](EventArchive.lean) · [Exact checks](check_event_archive.py) · [Reproduce](#reproduce)

Two connections change places. A second pair does the same. Reverse the
order of these two events and the clock can end up with exactly the same
wiring, register and heat transfers. How could the next step tell the
difference?

Give the [clock](SELF_WIRED_CLOCK.md) a memory whose initial contents
are random. It can use correlations in observations it has already
finished processing to record the order. One fixed feedback rule then
makes the two clocks step in opposite directions.

There is a sharp cost to doing this reversibly. Suppose the memory must
record up to a billion binary events, including when none has happened.
Allow one bad starting state in every 2⁴⁸. With the smallest possible
memory, a write needs a port carrying **1,000,000,048 clean bits**.
Add **one bit of memory** and **50 clean bits** per write suffice.
The result concerns peak port width in the machine defined below.
The billion-event example is an arithmetic consequence of a bound.

## What the writer can use

* The live memory has M states. A fixed decoder must return the whole
  word so far, including its length, from that memory alone. There is
  no separate age input. Between writes the memory holds.
* A binary event selects one of two fixed permutations of memory × port.
  Each write receives a fresh port in the same known state. The port
  has R possible states. Its output stays in the environment for
  inversion and is never available to a subsequent write.
* The same K distinct starting states must work for every word through
  length N, including the empty word. Other starts carry no guarantee.
  The writer has no other changing storage.

The problem is how to represent **nothing has happened yet**. With an
unknown initial state, that one answer has to occupy nearly all the
memory. On the first write, where can the differences between those
starting states go?

## Exact capacity

Let B₀ = K and Bⱼ₊₁ = ⌈Bⱼ/R⌉, so Bⱼ = ⌈K/Rʲ⌉. The Lean theorem
[`sharpCapacity`](EventArchive.lean) proves that a writer exists exactly when

    C(K,R,N) = Σ_{j=0}^N 2ʲ Bⱼ ≤ M.

**Necessity.** Fix a word. A reversible step keeps all distinct incoming
states distinct on the joint output. At most R can share a live output.
Induction gives at least Bⱼ live states after this word. The decoder has
to separate all words, even those of different lengths. Add the bounds.

**Construction.** Give each word h of length j its own Bⱼ slots numbered
from zero. On a clean port, append event b by

    (h, i) ↦ ((h followed by b, floor(i/R)), i mod R).

The remainder goes out on the port. For fixed b this partial map is
injective, so it extends to a permutation of the finite joint space.
The K slots for the empty word are good starts. No initialisation or
external counter is needed. Lean stores words newest symbol first.

**Control.** Replace each clean input by an independent uniform port,
starting with independent uniform memory. At every fixed input word
the live state remains uniform by permutation invariance. If the
empty answer has probability at least 1 − δ, the chance of reading
any particular nonempty word correctly is at most δ. A supply of
fresh wires alone does not do the job.

## Why one more bit changes the answer

Take m live bits and w port bits. Set M = 2ᵐ, R = 2ʷ and permit an
initial failure fraction 2⁻ʳ. For integers N,r ≥ 2 the exact minimum
fixed port width is

| Live bits m | Minimum w |
|---|---:|
| m < N + r + 1 | impossible |
| m = N + r + 1 | N + r |
| N + r + 2 ≤ m < (r + 1)N | r + 2 |
| m ≥ (r + 1)N | r + 1 |

Here is the conversion of the state bounds to bits. For m < r every
start must work, leaving no room for another answer. Otherwise put
T = 2ʳ, P = M/T and K = (T − 1)P.

1. The nonempty words alone require 2ᴺ⁺¹ − 2 slots (`floorCost`).
   They must fit in P. At the first possible m there are only two
   spare slots. Each of the two one-symbol words can have at most
   two slots since both need the same minimum. Equivalently K ≤ 2R.
   This suffices too, since all later widths can be one (`edge`).
   The smallest power of two R that works is M/2.
2. With one more live bit, P = 2ᴺ⁺². Summing RBⱼ₊₁ ≤ Bⱼ + R − 1
   with the binary weights gives (`roundingSum`)

       (R − 2)(C − K) ≤ 2K + (R − 1)(2ᴺ⁺¹ − 2).

   At R = 4T the right side is less than (4T − 2)P, so C fits
   (`oneMore`). Further live bits can be ignored by duplicating
   the construction in disjoint copies.
3. The first write requires 2K ≤ RP (`portFloor`), ruling out R ≤ T.
   For the only remaining candidate R = 2T, fitting implies
   (T − 1)C ≤ TK. Write C = K + 2C′ where C′ is the cost of a
   subtree starting with K′ = ⌈K/(2T)⌉. Then 2TC′ ≤ C and
   (T − 1)C′ ≤ K/2 ≤ TK′. Iteration gives C ≥ (2T)ᴺ
   (`narrowLower`). At M = (2T)ᴺ the widths through depth N − 1
   are (2T − 2)(2T)ᴺ⁻ʲ⁻¹ and the last is one. They fit exactly.
   `narrowUpper` also covers every positive integer multiple of
   that memory size.

For eight events and r = 3, the minimum port widths at 12, 13 and
32 live bits are 11, 5 and 4. For N = 10⁹ and r = 48, the first
two feasible memory sizes are 1,000,000,049 and 1,000,000,050 bits.
Getting the port down to 49 bits takes 49 billion live bits. Neither
gate complexity nor thermodynamic work is measured by this count.

## Where the events come from

Use the [self-wired clock](SELF_WIRED_CLOCK.md) unchanged through its
comparison. Its wiring π permutes 16 addresses. F(x) is the first bit
of π(x). The encounter draws a uniform four-bit U and independently
proposes an exchange τ of two distinct addresses. The old wiring
supplies the fifth control in (U,F(U)).

Write exactly when the five controls contain a single one **and** the
two proposed addresses have equal F values. The event bit is that
common value. The exchange then ties on every observation and is
accepted, changing π while preserving F. In reverse the two addresses
still agree exactly when they agreed before. On agreement F is
unchanged, so the new wiring, τ and U suffice to recover the write
decision and bit. Other encounters leave the archive alone.

There are 28 eligible pairs of each colour among 120 proposals. With
inverted parity as F, five of the 16 inputs U qualify. With an inverted
single input, two qualify. Thus a rule that stays installed writes a
fair symbol at rate 7/48 or 7/120 per encounter, respectively. These
are one-step rates given the current rule. Conditioning on future
survival could bias them.

## How the spent observations supply the port

The [original preparation](FIVE_WIRE_RELAY.md#how-the-observations-form)
produces X uniform and Y = X XOR D, then the accepted comparison sends
out (τX,τY). The write decision above is independent of the observed
scores given the controls and proposal. The spent pairs on a write
are therefore still independent under this conditioning.

Let χ be the sign of four-bit parity, and f = χ ∘ τ. The uniform
average of χf is either 1 or 3/4, since a transposition changes at
most two of 16 signs. For mixing weight a, the displacement kernel
has Walsh eigenvalues at weight s given by

    λₛ = 100 / (2ˢ (100 + s + a s(4 − s))).

These are the untruncated values. The finite cap can only raise them.
Each extra random collision multiplies a character's expectation by
a factor in [0,1] after averaging its label and coin. Both mixing
weights give λ₄ = 25/416. Expanding f in characters with the uniform
probability inner product gives a sum of nonnegative terms. Keeping
just the full parity term yields

    E[χ(τX)χ(τY)] ≥ (3/4)² · 25/416 = 225/6656 > 1/30.

Replace one of the eight bits of each spent pair with their XOR,
keeping the other seven. This reversible move gives an error bit d
whose sign has mean μ > 1/30. For an odd group of g such bits, output
their majority e and the g − 1 differences dᵢ XOR d₁. To recover d₁,
XOR e with the majority of zero and the differences. Complementing
an odd group flips its majority, which proves the inverse.

For g = 180,001 the probability that e is one is at most

    (1 − μ²)^(g/2) ≤ exp(−g μ²/2) < exp(−100) < 2⁻¹⁴⁰.

For the first inequality apply Markov's inequality to z raised to the
sum of the signs, with z = √((1 − μ)/(1 + μ)). Fifty disjoint groups
use 9,000,050 of the existing 32 million pairs. Use their majorities
as the port, with zero as its clean input. Keep the outgoing port
and all residual bits. Even when a majority is wrong, the full
permutation still inverts. In reverse, undo the archive update,
restore the spent pairs, undo the comparison, then undo preparation
and the register steps. The exchange labels and auxiliary wires
of the original model remain available for this inverse.

There are no extra bath exchanges in this idealised degenerate logic.
The hot and cold inputs, fresh labels, retained output wires and a
circuit that can perform these permutations are resources. No cost
for building, operating or resetting such a circuit has been derived.

## When the history changes the future

Before each encounter read the two most recent symbols. If they are
01 in chronological order, interchange forward and backward register
steps for that encounter, including the payload operation. Otherwise
keep the usual direction. This rule also covers an empty or one-symbol
record. It does not change the heat transfers, wiring or gate. The
inverse sees the old record after undoing the write. A fixed rule's
permutation order is unchanged, but counting net transfers across
changes of direction would now give the wrong phase.

For an explicit pair of histories, start with inverted parity, an
empty record and U = 0000 for each of two encounters. Exchange two
addresses of colour zero and two of colour one, in either order.
The exchanges commute. Both comparisons tie. The same two thermal
tapes can give zero net transfer and X = Y throughout, hence clean
ports in both runs. The two initial steps use the usual direction.
The final wiring and register agree. On the next positive unit, from
register 00001 and payload zero, the 01 history goes to 00000 and
the 10 history goes to 00010. Both leave the payload zero. This is
an existence witness. The two extreme tapes need not be typical.

## A finite reliability statement

Start the 1,000,000,050-bit archive uniformly and independently at
launch. Count the first billion encounters, including learning. With
failure probability below **3.1 × 10⁻¹³**, all prefixes on the actual
trajectory are readable, a protected rule has formed by encounter
256,000 and stayed installed to the horizon, and the archive has
received over 50 million events.

The [previous acquisition and retention estimate](SELF_WIRED_CLOCK.md)
costs less than 3 × 10⁻¹³ in failure probability. Couple to a copy
holding the rule at encounter 256,000 fixed for the remaining
H = 10⁹ − 256,000 encounters. On success the two event streams agree.
Given a protected rule at that boundary, the frozen count is binomial
with rate at least 7/120. A deficit of 0.001 H has probability at most
exp(−2H · 0.001²) < 2⁻¹⁴⁰ by Hoeffding's inequality, and even that
reduced count exceeds 50 million. This comparison avoids conditioning
the fresh inputs on future success.

Add the bad-start fraction 2⁻⁴⁸ and at most 50 · 10⁹ · 2⁻¹⁴⁰ for port
errors. The union bound requires no independence between learning
and recording. The exact writer works on every word with clean inputs.
The noisy-device guarantee is for one random trajectory.

## Reproduce

Use Python 3.10+ and a built Lean 4.36.0 project with
[Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From the repository root run

    python3 -B atlas/check_event_archive.py
    sh atlas/check-event-archive.sh /path/to/mathlib4

Lean proves the capacity equivalence, the stated state-count lemmas
and selected arithmetic inequalities. The binary table follows by
the conversions above. The Python audit compares 3,465 budgets,
exhausts a small writer and its inverse, and checks both collision
kernels, the extraction identities at small sizes and the two orders.
The physical interpretation, probability argument and composition
with the previous clock are on paper. No billion-event run was made.

The feedback rule, event definition, order of encounters and available
interactions were supplied. What the clock acquires is its wiring
rule and the particular history it subsequently uses. The example
leaves open how such a writer or its use could itself emerge.

This is an AI-assisted mathematical construction. No priority claim
or empirical inference is intended.
