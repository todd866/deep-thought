# What does a noisy reversible relay require?

[Earlier exact limit](HIDDEN_DYNAMICS.md) · [Lean](RelayErrors.lean)

Let each of two commands preserve the same probability measure μ on
the state space. Choose n fair commands independently of each other and
of the initial state. After each update, apply the same measurable binary
readout to the state. The readout has no direct access to the command.
An error is the XOR of the command and the reading. Include any internal
memory in the state. No dimension, mixing or error independence assumption
is needed. The upper bound does not even require injectivity.

## An exact identity

From initial law μ, every error word e and measurable terminal event E obey

    Pr(errors = e, terminal state in E) = 2^(−n) μ(E).

For a specified first error, the two possible first commands select
complementary readout sets in the post-command state. Pull each set
back through its own command. Measure preservation lets us add their
measures in the post-command coordinates, giving the mass of the
remaining event. Repeat. This argument proves independence from the
terminal state, not from the initial state or command word. In particular
postselecting the final state alone cannot improve the error distribution.

## The price of preparing a working relay

Start instead from μ conditioned on a measurable B of positive measure.
If the error word lies in a predetermined family A with probability
at least p > 0, then

    p μ(B) ≤ |A| / 2^n.

This follows by restricting the initial mass in the identity above.
The Lean mass is unnormalised, summed over all command words. For all
patterns with at most k mistakes the numerator is the binomial sum
from j = 0 to k of choose(n,j). The prepared ensemble may have strongly
dependent errors of any shape. A high average per-tick accuracy alone
does not imply the stated window success probability.

For 100 commands, at most ten mistakes and p = 0.99, there are
19,415,908,147,836 acceptable words. The prepared fraction is at most
1.5472 × 10^(−17), or at least 55.84 bits of negative log volume.
This is neither a count of physical dimensions nor a heat measurement.

## Sharpness and the role of history

Use an n-bit circular tape, oldest slot first. Rotate the oldest bit to
the end, XOR it with the command, then read the last bit. Each update is
bijective. For the first n commands the complete error sequence equals
the initial tape for *every* command sequence. Thus choosing precisely
the acceptable tapes gives μ(B) = |A|/2^n and p = 1. The Lean proof
checks equality of the good initial set with A, and verifies the update
on lists and length preservation. Uniform measure on each fixed-length
slice is invariant under these permutations.

The effective arrow here comes from the prepared ensemble and the
restricted readout. The theorem assumes an ordering of commands.
To test it physically one needs an independently justified invariant
measure and preparation model. Feedback from past outputs, biased
commands, a direct input wire or unmodelled resetting can change the
bound. This is a result about the stated model, with no priority claim.

Run atlas/check-relay-errors.sh for the Lean checks and axiom audit.
