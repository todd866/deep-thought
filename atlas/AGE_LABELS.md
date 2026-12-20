# Six visible labels, seventeen internal states

The [phase-driven registers](PHASE_MEMORY.md) determine the most recent
three input bits after eleven writes when the exact age is known.
[Without the count](UNCLOCKED_MEMORY.md) the guarantee starts at sixteen.
How little age information restores the earlier guarantee?

[AgeLabels.lean](AgeLabels.lean) gives two exact answers. The side channel
reports only a function of the number of writes. Readout may occur after
any finite number of writes from eleven onward. Inputs and allowed errors
are unrestricted as in the earlier model.

## What the decoder needs

Six labels suffice. Report 11, 12, 13, 14, 15 or “at least 16”.
The first five use the known-age theorem. The last uses the decoder
that works without knowing the age. This takes three fixed-length bits.

For necessity, take ages 11, 12, 13, 14, 15 and 18. For each of the
fifteen pairs, Lean verifies two histories at those ages with identical
register readings and distinct three-bit suffixes. Different pairs can
use different readings. Consequently each age in this set needs its own
label. This lower bound concerns age-only labels, independent of the
readings and inputs.

## What the generator needs

A deterministic machine starting at zero writes, receiving one identical
tick per write, and reporting a function of its current state requires
exactly seventeen states. Count from zero through sixteen, then stay at
sixteen. Combine the early labels before eleven since no guarantee is
required there. This implementation needs five fixed-length state bits.

Why can't a large repeating clock do the same job? The label at write
fifteen must differ from every label at writes 23 and later. A repeat
among states zero through sixteen forces periodic behaviour starting
by fifteen. That would eventually reuse the forbidden label. Any finite
autonomous clock with an injective tick also fails, since its orbit is
periodic from the start.

This separates a one-time record of progress from a recurring phase.
The impossibility concerns an unbounded readout horizon. A finite
deadline, access to additional oscillator state or a reset signal changes
the problem. No claim about heat or fundamental irreversibility follows.

Run `sh atlas/check-age-labels.sh` and `sh atlas/check-tests.sh -p test_age_labels.py`.
