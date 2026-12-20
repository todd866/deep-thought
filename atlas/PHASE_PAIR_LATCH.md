# The wiring determines which groups remember

In the [first latch](PHASE_LATCH.md), one actuator compared the parity
of the whole population at two successive samples. Here each interaction
involves just two drivers. The new rule preserves the same collective
bit and changes how the individual histories evolve.

## One round

Arrange the drivers in disjoint directed rings. Each driver i takes its
signal from its successor σ(i). A one-driver loop means self-feedback.

1. If the successor's current and incoming bits differ, flip both of
   driver i's corresponding bits.
2. Apply this gate once per driver, in any order.
3. Shift all histories one sample forward.

Flipping both entries preserves their difference modulo two. Each gate
therefore leaves every signal unchanged. A round of gates gives the same
result in any order and repeating the gates undoes them. The full inverse
shifts back before applying the gates. The common shift still requires
the round to finish.

## Which memories survive?

For a group S, its current parity changes by the sum modulo two of the
change signals on S and on σ(S). Signals in the overlap cancel. Since
every initial pattern of signals is allowed, the group keeps its parity
for every initial state exactly when σ(S) = S.

* A single ring preserves the whole population's parity. Every nonempty
  proper group has some initial state where its parity changes.
* Splitting the ring into two loops preserves both loop parities.
  They can be chosen independently. Every union of loops also works.

This classifies parities of fixed subsets at the current column. Other
kinds of conserved quantities are outside the claim.

Omitting any one driver leaves the global bit ambiguous even with the
complete future internal states of every other driver. Complementing
the omitted row commutes with the update and reverses global parity.

The construction assumes a permutation wiring and engineered binary
gates. It leaves open how such wiring could form or persist in a
physical oscillator system.

[Lean source](PhasePairLatch.lean) · Run `sh atlas/check-phase-pair-latch.sh`.
The independent test `python3 -B -m unittest atlas.test_phase_pair_latch`
enumerates all two-column inputs, permutation wirings, gate orders and
subsets for one through four drivers.
