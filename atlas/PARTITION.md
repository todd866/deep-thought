# Independent groups have a measurable cost

In the [shared-label model](TRIO.md), each reader sees a local offset
plus a bit with error strictly below 0.1. A coordinator knows the offsets
and broadcasts one reliable message. Every bit must be recovered locally
for every possible input. We count the fixed length of that broadcast.

An independent group uses only its own offsets to choose a label. Every
label in its alphabet occurs for some input. Groups have disjoint inputs
that may vary freely, so every tuple of labels occurs. The final packer
may use **any injective encoding** of these tuples into one message.
This excludes protocols that discard part of the tuple and rely on side
information to recover only the desired bits after packing.

## A bound even when the groups differ

Let n be the population and g the number of nonempty groups. With
b = ceil(log₂ n), a bit-optimal independent scheme must satisfy

    g < 4(b + 4).

At n = 1,024 this gives at most 55 groups. A sharper Lean calculation
uses the exact powers. A joint encoder fits in 1,366 bits, while 47 or
more independent groups need at least 1,367. With at most 46 groups,
one must contain at least 23 readers since 46 × 22 = 1,012.
These are necessary conditions.
They do not say a partition meeting the conditions is optimal.

The reason is stronger than integer rounding. The first reader needs
three labels. Each subsequent reader multiplies the lower bound by at
least 5/2. Thus a group of size s needs at least (6/5)(5/2)^s labels.
For g groups the factors of 6/5 multiply, and four such factors exceed
two. The independent product therefore needs at least

    2^floor(g/4) (5/2)^n

labels. A [joint encoder](RATE.md) can use at most 6n (5/2)^n labels.
When g ≥ 4(b + 4), the independent product is more than twice the
joint upper bound. This saves at least one whole bit even if the
original packer used every available bit efficiently.

## A fixed cap

For any cap K on group size, Lean proves a one-bit saving whenever

    n > K max(56, 4K).

This conservative threshold avoids logarithms. The bound above can be
much tighter. For trios the [direct comparison](RATE.md) already gives
a saving at 66 readers.

[Partition.lean](Partition.lean) proves the product bound, joint
comparison, fixed cap threshold and packing implication. The logarithmic
comparison takes an arbitrary integer b with n ≤ 2^b. The 23-reader
conclusion follows by arithmetic. Run `sh atlas/check-partition.sh` and
`sh atlas/check-tests.sh -p '*slip*.py'`.

Nothing here prices the communication needed to coordinate a group,
the storage of its code or the time to select a label. Shared constraints
on possible offsets could also remove the full-product cost. These are
separate questions for any biological interpretation.
