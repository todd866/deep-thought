# A reader can protect the history that powers it

[Lean](MemoryUpkeep.lean) · [Exact checks](check_memory_upkeep.py) · [Reproduce](#reproduce)

The [previous weight](HISTORY_LIFT.md) could gain energy by using a
clock's past. Here that same weight protects the recent memory the
clock needs to keep gaining energy. The protection can fail. The
machine starts empty with its four contacts disconnected, and it
receives no signal saying when it has learned a useful rule.

Move the motor's sample by one write. With the same thermal input
law, memory, hardware and initial state, the effect of adding storage
changes dramatically.

| Storage capacity | Mean writes between memory replacements | Sample after shifting |
|---:|---:|---:|
| 4 | 355 | 118 |
| 16 | 6,818 | 135 |
| 32 | 213,264 | 135 |
| 64 | 198 million | 135 |

The table holds the learned rule fixed and includes the recovery
period after each replacement. A separate finite-horizon calculation
below allows the rule to form and change.

## One encounter

Keep the [four-contact acquisition circuit](FOUR_CONTACTS.md) and
the [thermal preparation and four-write delay](HISTORY_LIFT.md#the-wiring).
The controller uses the most recent four bits W of its writing queue.
A write is a same-colour proposal. It always ties and occurs with
probability 7/15. Its colour b is fair. The proposal can equivalently
be drawn in output coordinates and pulled back through the current
permutation. Thus the write schedule and colours can be generated
independently of the bath supplies in advance.

At a write, z is the bit exposed by the delay. After four writes it
is a prepared digit of bias Pr(1) = 1/4 XOR the parity of the last
four **actual** colours. The delay is separate from W and continues
to advance on every write. The ordinary reader c applied to W is
the fifth control, using the second mixing arm and old answer function.
Once installed it is the complement of parity(W).

The motor uses x = z XOR (1 XOR c). In the comparison machine only
the motor reads the fifth control on the provisionally shifted word
(b,W₀,W₁,W₂) instead. Reuse the same retained mixing coins and missing
contact inputs for that evaluation. Both machines use the old W for
the original wiring comparison. Call the second reading **premature**
because it includes b one event before b belongs in the exposed digit's
mask.

Use the same eligible spare hot bit h as in the previous weight.
It is excited with probability 2/5. Eligibility has probability
p = 13/88 per write and is independent of the digit, colour and h.
Let the height range from zero to L. After shifting the queue, on
an eligible write choose independently between two reversible contacts.

* With probability 1−r the motor exchanges (n,0,1) and (n+1,1,0)
  in (height,x,h) coordinates for n < L. Its interior increment is h−x.
* With probability r the maintenance contact exchanges (n,1) and
  (n+1,0) in (height,h) for n < L. Its interior increment is 2h−1.
  At the unmatched bottom state (0,0), swap the newest four cells of
  the shifted queue with a fresh fair four-bit word. At (L,1) hold.

Other unmatched states hold. Nonwrites and ineligible writes make no
ladder contact. The queue and pipeline still advance on ineligible
writes. Retain the routing labels, outgoing spare word and spent wires.
The maintenance operation is an involution, energy n+h is conserved,
and only an unpaid maintenance attempt replaces the queue. In reverse
undo that contact first, then recover the old proposal and W as in
the [clock](CLOCK_DELAY.md#where-the-displaced-bit-goes). On a motor
step the queue was untouched after shifting. Both candidate readings
are recoverable, so the [lift inverse](HISTORY_LIFT.md#a-physical-test-of-the-link)
still applies. No branch discards a displaced word.

This is a supplied mechanism of vulnerability. The hot and cold baths,
comparison circuit, delay, contact routes and a supply of fair spare
cells remain necessary in this example. Its energy balance concerns
the weight and these contacts. It does not pay the whole cost of
preparation, fabrication, or restoring spent inputs.

## How storage changes lifetime

First hold the inverted-parity rule and four closed contacts fixed.
Measure duration in writes. If x has excitation probability q, the
up and down proposal probabilities including idle writes are

    u = p [2r/5 + (1−r)(2/5)(1−q)]
    d = p [3r/5 + (1−r)(3/5)q].

A replacement has probability s = 3pr/5 at zero. This is already part
of the downward proposals. Assume 0 < r ≤ 1.

**Once the memory matches**, the timely motor recovers q = 1/4.
The prepared digits are independent and used once in order.
Consequently

    ρ = u/d = 2(3+r) / [3(1+3r)].

Its drift is positive precisely for r < 3/7. The premature motor
incorporates an independent fair colour, so q = 1/2 even conditional
on the entire previous state. Its ratio is always 2/3.

Let Eᵢ be the expected time to the next replacement from mature level i.
It is finite, since L+1 consecutive downward maintenance attempts
force a replacement from any level. Write gᵢ = Eᵢ₊₁ − Eᵢ for i < L
and g_L = 0. First-step conditioning gives

    s E₀ = 1 + u g₀,       d gᵢ = 1 + u gᵢ₊₁  for i < L.

Substitution gives **s E₀ = 1 + ρ + … + ρᴸ**. The premature mean is
bounded by 3/s for every capacity. The timely mature mean grows
exponentially below the critical upkeep share, linearly at it and
stays bounded above it.

**Recovery matters.** Immediately after replacement the XOR error
between W and the true word is a fresh uniform word. Each write
shifts in zero error until the next replacement. The four successive
parities of the original error word are invertible triangular sums,
hence four independent fair bits. Until another replacement each
unconsumed error bit remains fair conditional on the earlier ones
and the motor path. The prepared digits are independent of those
errors. Thus the first four steps after damage use the fair-digit law
unless another replacement intervenes.

Let Q be the one-step transition matrix of the fair-digit ladder with
the replacement branch removed. Starting just after a replacement at
zero, the exact mean interval is the zero entry of

    (I + Q + Q² + Q³) 1 + Q⁴ E.

Four ineligible writes have probability (1−p)⁴ and return to mature
level zero. This supplies a lower bound (1−p)⁴ E₀. At most four
levels can have been gained by recovery, and each of the first four
increments gᵢ is bounded by E₀ s/d. Thus the same three growth regimes
hold for the full interval. The table uses r = 1/4. The asymptotic
statement is about the fixed rule only.

## Can it get started from empty?

Now let the population learn, with r = 1/4 and L = 320. From any
initial wiring and queue, including all contacts open, the following
two claims hold jointly with probability greater than 1−10⁻¹⁵
in a pair of runs with the specified input laws. Observe encounters
after 10⁹ through 10¹¹ inclusive.

* The timely reader holds the correct recent word throughout this
  window with no replacement.
* The premature machine suffers at least **150 million replacements
  that leave the wrong parity**. This counts actual disagreement with
  the newest four colours immediately after a replacement.

This estimate is conservative. It uses a finite calculation and
bounds rather than a simulation of the full horizon.

### Acquisition survives the new branch

In the [original lower recursion](FOUR_CONTACTS.md#counting-all-starting-states)
the value depends on the word only through its parity. This holds at
step zero. The unlike update depends on parity and leaves the queue
alone. On writes the two possible shifted words have opposite parities,
so their continuation is the average of the two parity values. The
replacement event at a write depends on the initial level and fresh
maintenance choices, independently of b. A replacement word also
has fair parity. Thus the same recursion and rounding give the original
bound uniformly over the new hidden variables. Once installed the
score margin works for every W.

In either run, except with probability at most

    δ = (3/8)^40 + 10¹¹(2^(−90) + 32000000 · 2^(−128)) < 10⁻¹⁶,

the rule is installed by encounter B = 280 million and remains so
through H = 10¹¹. For the following estimates couple to a process
with the rule held installed from B. On the stated good event the
two agree. Use fresh inputs in the held process and add δ at the end.
Conditioning the future baths on successful installation and survival
could bias them.

### Reaching and holding the top

In the 720 million encounters after B, Hoeffding's inequality for
the independent write indicators puts the chance of fewer than
135 million writes below exp(−40). Use 512 successive blocks of
4 + 262144 writes, leaving at least four writes to spare. One may
extend the held process with extra independent writes for this
estimate and add the probability of too few writes separately.

In a block first require four ineligible writes. They restore W and
flush the previous delay cells without moving the ladder. The four
newly prepared digits and later ones are independent of this event.
While W is correct, the ideal unconstrained increments are independent
with up and down probabilities p·13/40 and p·21/80. This uses the
write-time law with the rule held fixed. Earlier digits affect no
later motor action after their one use.

From any starting height, the probability of ever proposing to go
below zero in this unconstrained walk is at most a = 21/26. Indeed
a raised to the running height is a martingale. Stopping at the first
negative height or a finite deadline gives the bound, then let the
deadline increase. The probability of gaining less than 320 by
262144 writes is below exp(−8) by Hoeffding with mean p/16 and
increment range [−1,1]. Until hitting the top or attempting to go
negative this walk coincides with the machine. Hence the conditional
probability of reaching the top with correct memory in a block
exceeds (1−p)⁴ (5/26 − exp(−8)) > 1/10. Missing in all blocks costs
at most (9/10)^512.

Stop at the first such hit during a qualifying block, without looking
at the unused prepared digits. In this argument reveal a prepared
digit only when it reaches the motor. In the held process the other
wires depending on it cannot affect the projected walk. The event
of hitting is adapted to that smaller history. Before any return to
zero the projected walk is the same reflected walk. From height n
the probability of reaching zero in t writes is at most

    aⁿ + t aᴸ.

Induct on t using the harmonic identity at interior levels. At the
top, clipping an upward step increases the expected potential by
at most aᴸ. Thus the return probability from the top through the
horizon is at most (H+1)aᴸ < 10⁻¹⁸. Reaching the top once suffices.

### What one mistimed read costs

For the premature clock let D mark a replacement that leaves the
wrong parity. On each write the expected increment after charging
five units per D in the **analysis only** is

    E[Δn − 5D | past, write]
      = p [ (1−1_top)/4 − 3(1−1_floor)/8 − (5/2)(3/20)1_floor ]
      ≤ −p/8.

The new colour makes the motor digit fair before the routing decision.
A replacement word has wrong parity with probability one half even
given the true colours. No indicator of error is wired into the device.

Per encounter the upper mean is −(7/15)p/8. The variable lies in
[−5,1]. For N = 99 billion encounters, fewer than 150 million such
events would require an upward deviation of at least

    N (7/15)p/8 − 320 − 5·150000000.

The conditional Hoeffding bound exp(−2·deviation²/(36N)) is below
exp(−5000). Add the two acquisition bounds and all the tails above
to obtain the joint guarantee.

## Reproduce

Run with Python 3.10+ and a built Mathlib checkout.

    python3 -B atlas/check_memory_upkeep.py
    sh atlas/check-memory-upkeep.sh /path/to/mathlib4

The Python audit compares the four-step formula to a recursion over
all 16 error words using rational arithmetic at seven capacities and
three upkeep shares. It also checks the numerical tail margins.
The 18 Lean theorems include the reversible maintenance operation,
error-word bijection, drift laws, mean telescoping, finite-horizon
hitting bound and scalar inequalities. The acquisition transfer,
filtration, renewal interpretation and concentration arguments are
written proofs using the earlier clock result. AI-assisted work,
with no empirical or priority claim. Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
