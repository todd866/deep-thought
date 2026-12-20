# One extra channel changes what every observer can recover

Take n ≥ 5 binary questions. Require every binary pattern to be reproduced
within uniform absolute error ε = 1/(n−1) by nonnegative weights times
nonnegative channel activations. An observer can inspect the weights and
omit one question. A remaining question has a majority if on some channel
it outweighs all the other remaining questions combined.

**The minimum number of channels that permits every such selection to
miss at least one majority is exactly n+1.** At n channels there is at
most one question that can ever lack a majority on a selection containing
it. Dropping that question works. At n+1 the [two-question construction](TWIN_EDGE.md)
defeats all choices simultaneously. In both cases a threshold of 1/2
recovers every binary answer. The extra channel makes distributed
organisation possible without changing the binary answers.

## The geometry behind the lower bound

Write A for the square matrix of weights. The approximation assumption
forces A to be invertible and its nonnegative cone to contain the whole
inner box [ε,1−ε]ⁿ. To see why, take any linear functional nonnegative on
the columns. Ask for the binary pattern that is one exactly where its
coefficients are negative. The approximate output has functional value
at most that of every point in the inner box. So the functional is
nonnegative throughout that box. Applying this to both signs of any
left null vector shows that the null vector vanishes. The rows of the
inverse are then nonnegative on the box.

Let b be the all-low corner and sᵢ the corner with only i high. Every
coordinate of A⁻¹b is strictly positive. If one vanished, raising each
coordinate of b in turn shows that row of the inverse has nonnegative
entries. Its value at the strictly positive b could vanish only for a
zero row. For distinct i and j, sᵢ + sⱼ − b also lies in the box.
Consequently **every channel is active on at least one of sᵢ and sⱼ**.

Suppose i lacks a majority on a block of n−1 questions. At sᵢ the high
value exactly equals the sum of the n−2 low values in the block. Since no
channel can favour i strictly, every channel active there must tie.
On each such channel i therefore outweighs or ties each other member
individually.

If a different j failed on another block, choose a shared question r
distinct from both. This is possible for n ≥ 5. By the preceding coverage
argument, on every channel the weight of r is bounded by the sum of the
weights of i and j. At sᵣ this would imply 1−ε ≤ 2ε, a contradiction.

The box corners are mathematical probes derived from the factorisation.
They need not be observed inputs. The result concerns the full binary cube,
access to the weights and nonnegative factors. It does not show that an
observer can infer the wiring from binary outputs alone.

[Inner box proof](InnerBox.lean) · [Exact minimum](AdaptiveMajority.lean)
including `fiveHundred`. Run `sh atlas/check-inner-box.sh`,
`sh atlas/check-adaptive-majority.sh` and
`sh atlas/check-tests.sh -p 'test_*edge.py'`.
