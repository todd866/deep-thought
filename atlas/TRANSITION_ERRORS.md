# What it costs a reversible observer to read change

[The earlier example](REUSE_ENTROPY.md) lets a control bit govern every
channel. Comparing two successive readings of one channel reveals the
bit. That comparison assumes access to the earlier reading. Here the
observer must provide that access internally.

## The observation rule

The observer has a finite memory M. When it sees a bit a, it updates
memory by a permutation Pₐ. At the next bit b it reports whether the bit
changed, using b and its updated memory. It then processes b in the
same way. It has no lap counter, external archive, reset, feedback to
the source or direct access to its hidden rule. Reading the answer does
not overwrite memory. The model assumes ordered interactions, with no
duration assigned to them.

## A conservation law for mistakes

Fix the final bit b. There are n earlier bits. Let E be the n-bit string
marking which answers were wrong. For every reader the map

    (earlier bits, starting memory) ↦ (E, final memory)

is a bijection. Given the last memory and b, compute the last guess.
The last error tells us whether to flip that guess, revealing the actual
change and hence the penultimate bit a. Undo Pₐ and repeat. The error
string is a mathematical diagnostic. The observer has no access to it.

This gives three consequences.

1. For S admissible histories, A allowed starting states, F allowed
   final states and E allowed error strings, |S||A| ≤ |F||E|. For at
   most k mistakes, at most Σ_{j=0}^k binomial(n,j) strings qualify.
   This is a necessary condition. It need not suffice for a fixed reader.
2. Exact reading for every history from one prepared state requires
   at least 2^n memory states. An n-bit register starting at zero achieves
   it for n positive. Rotate the last bit to the front and XOR it with
   the arriving bit. For the first n updates, each arriving bit meets
   a fresh zero. Compare the new front with the next observation.
   Each update is reversible and uses the same rule.
3. With independent fair earlier bits and independent starting memory,
   conditional on fixed b, let eᵢ be the probability of mistake i.
   In bits, the [entropy budget](REUSE_ENTROPY.md) becomes

       Σᵢ (1 − h₂(eᵢ)) ≤ H(final memory) − H(starting memory).

   Lean proves this in equivalent deficit form using natural logarithms.
   If the memory returns to its initial law for this b, the entire error
   string is uniform and independent of the final memory. Even correlated
   patterns of errors cannot survive this return condition. Restoring the
   unconditional law after averaging over b is a weaker condition.

## A persistent rule is a different source

With fixed hidden d, the next observation is a XOR d. There are only
two possible histories per final bit. The exponential lower bound above
does not apply. Yet the joint update (a,m) ↦ (a XOR d,Pₐ(m)) is a
permutation for either d. Both permutations have a common positive
return time and all its multiples are return times. From the same
initial sensor and memory, the reader must therefore give the same
answer for both rules arbitrarily late. One fixed rule forces recurring
mistakes. This strengthens the interpretation of the two-snapshot
example and complements the [blank observer](BLANK_ORBIT.md) calculation.

A prepared reference already correlated with d, a growing archive or
an irreversible overwrite changes the task. None of these state counts
is a work or heat estimate. Deriving physical costs requires specifying
the preparation, coupling and reset mechanism.

[Lean proofs](TransitionErrors.lean) cover recovery, entropy, exact size,
construction, packing and common returns. Run atlas/check-transition-errors.sh
and python3 -B -m unittest atlas.test_transition_errors atlas.test_transition_return.

[Finite thermal accounting](TRANSITION_HEAT.md) splits hardware into a
reusable register and a Gibbs bath and bounds the energy change required
for a nonuniform string of mistakes.
