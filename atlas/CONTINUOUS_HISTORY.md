# What survives when the clock runs continuously?

[Clock detection](CLOCK_DETECTION.md) gives an optimal one-bit summary of
each triple for independent trials. Here each block ends precisely where
the next begins. There are two different conclusions about this change.

## The parity clock still works

Represent a sign by a bit, so multiplication becomes XOR (⊕). The state
(x,y) holds AB and CA, and BC is x ⊕ y. During the first and second
intervals the state changes by XOR with pairs f and g respectively.
For given increments each update is its own inverse. Read AB at the
start, BC in the middle and CA at the end. Their parity reduces to

    x ⊕ (x ⊕ f₁ ⊕ y ⊕ f₂) ⊕ (y ⊕ f₂ ⊕ g₂) = f₁ ⊕ g₂.

Even a starting state determined by the whole increment tape cancels.
For independent blocks of increments the resulting bits therefore have a
product law. No phase reset is required. The two increments within one
block may be dependent. In the [original sign model](PHASE_HISTORY.md)
with unit gaps, no read noise and independent steps, the mean sign of
this bit is (ab)(ac). A parity-only observer can use the same decision
rule as before. The previous lower bound on all observers does not
automatically transfer to continuous histories.

## The full stream has another observable

The first readings in consecutive blocks differ by f₁ ⊕ g₁. Also the
last and next first readings give both coordinates at their shared
endpoint. This extra information matters even in the original model.

Take two consecutive blocks, independent fair initial signs and b = c = 1/2.
Distinguish a = 1/2 from a = 0 with equal prior probabilities. The
[exact test](test_continuous_history.py) sums over sign trajectories and
chooses the more likely hypothesis at each observed outcome.

| Record | Optimal success |
|---|---:|
| Two parities | 1057/2048 |
| Six readings | 1069/2048 |

The advantage is 3/512. This calculation uses exact rational arithmetic
and compares the same two hypotheses under both observation rules.

## An arbitrary message outside the parity record

In a separate driven example set f = (0,0) and g = (message bit, tape bit).
Then each parity equals its tape bit. The XOR of successive first readings
recovers the message bit. For fixed tape and initial state, N blocks
admit exactly 2^(N−1) full traces for N ≥ 1 as the message varies.
The first N−1 message bits can be decoded and the last has yet to affect a
reading. Every trace gives the same parity sequence. With fair initial
coordinates independent of the inputs, an isolated block at any fixed index
also has the same law for every fixed message, since XOR preserves uniformity.

The message is supplied externally. This establishes a reversible way
to carry information through a boundary, without explaining how the
inputs arise or how an observer builds a clock autonomously.

[Lean](ContinuousHistory.lean) checks cancellation, the finite product
law, shared endpoints, reversibility given increments and pointwise
message recovery for arbitrary streams. The trace count follows by the
argument above and is tested exhaustively through five blocks. Run
atlas/check-continuous-history.sh and python3 -B atlas/test_continuous_history.py.
