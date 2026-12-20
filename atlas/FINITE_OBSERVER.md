# A clock that never repeats and observers that must

At tick t the binary odometer shows t modulo 2ⁱ at level i. The whole
[compatible record](LAVER_PROJECTION.md) distinguishes every two ticks.

A fixed continuous sensor on the full inverse limit with discrete output
produces a sequence with period 2ⁱ for some i. Conversely, every such
sequence comes from exactly one continuous sensor. This classifies all
these observations, including sensors that inspect the entire state.

For instance, a three-colour sequence that cycles through all three
colours in order cannot be read this way. A device with its own counter
could produce it. That would add state to the observation model.

## What forces the repetition?

For any tower of compact Hausdorff spaces with continuous projections,
take a closed collection of pairs of complete states excluding identical
pairs. The pairs agreeing at level i form nested compact subsets of this
collection. If all were nonempty, their intersection would contain two
different states agreeing at every level. Thus one level separates all
the pairs in the collection.

For a continuous discrete sensor, use pairs with different outputs.
The result is an exact factorisation through one level. For a continuous
metric sensor, use pairs at least ε apart in output. On the binary clock
this gives a shift by 2ⁱ with output discrepancy below ε at every tick.

Continuity on the complete space matters. A one-bit test that singles
out the initial tick is discontinuous. The full hierarchy has infinitely
many levels, which does not imply infinite topological dimension.
This is a formalisation of standard compactness and odometer ideas.
For related real-valued sampling, see [Avila, section 2.2](https://w3.impa.br/~avila/limit.pdf#page=3).

[Lean](FiniteObserver.lean) · Run `sh atlas/check-finite-observer.sh`.
