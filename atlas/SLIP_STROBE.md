# When does a partial clock preserve the whole trajectory?

A downstream rotor moves on alternate ticks, with an unknown choice of
even or odd update. Each move adds 1 or 7 modulo 14 according to its
input. Both change its phase. Consider exact phase samples on a fixed
set S of ticks, including the known initial phase at 0.

**The samples uniquely determine every possible phase history if and
only if both conditions hold.**

1. Every pair of consecutive ticks contains at least one sample.
2. At least one pair of consecutive ticks contains two samples.

This is SlipStrobe.criterion. It quantifies over arbitrary driving paths
and either update schedule for one rotor.

## Why the two conditions do different jobs

A consecutive pair reveals the update parity by whether its phases differ.
Each missing tick then equals its left or right neighbour, chosen by that
parity. The two neighbours are both present. The pair used for calibration
can occur arbitrarily late, so this statement allows retrospective decoding.

If ticks n+1 and n+2 are both absent, choose a rotor active at n and n+2.
Exchange increments 1 and 7 between those updates. The paths disagree
exactly at the two missing ticks and agree forever afterwards. Even a
known update parity cannot repair this loss.

If there are no gaps of length two and no consecutive samples, S is the
even ticks. Under a constant input, moving first or waiting first gives
identical even readings and different odd readings. A single odd reading
anywhere repairs the ambiguity for the entire past and future.

## Consequence for the reversible chain

The sufficient direction applies at every downstream site, for arbitrary
layouts and input histories. SlipStrobe.chain proves that knowing the
initial phase and observing only odd ticks preserves the full phase path.
If the phase at tick 1 differs from the initial reading, each missing positive
even tick copies the preceding odd tick. Otherwise it copies the following
odd tick. Reconstruction needs at most one tick of lookahead.

Thus the [two-pulse protocol](SLIP_DOUBLE.md) still needs exactly m−1
fresh trials for m ≥ 2 with odd-tick endpoint observations and known
initial phase. The source pulses remain precisely timed. The protocol
only adapts between trials. The lower bound already allows every reading.
This consequence combines the earlier bounds with the sampling theorem.

The converse concerns arbitrary inputs to a single rotor. A particular
chain may constrain those inputs. Loss of a trajectory also need not
imply loss of the specific layout statistic. Measurements here preserve
full phase, including the distinction between phases separated by 7.

Run atlas/check-slip-strobe.sh to check the Lean proofs.
