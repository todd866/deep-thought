# One pulse duration selects a relative phase program

Use the eight baseline amplitudes at a [successful trigger](PHASE_TRIGGER.md).
During writing, keep the reference fixed and let the seven followers
rotate at rates 1, 2, 4, 8, 16, 32 and 64 in normalised angular units.
All start and stop together. Only the duration changes between programs.

For every seven-bit word there is a duration between 0 and π for which
each follower lands in the desired half-circle. Any common duration
error strictly smaller than π/256 preserves all seven choices. The
reference sign is fixed, giving one representative of each of the
128 relative classes.

## How the timing encodes the word

Read the signs of cos(2ʲτ) in order. Start the empty word at π/2.
To prepend a bit to a word with duration u, use u/2 for a positive
first sign or π − u/2 for a negative one. Doubling the result either
recovers u or reflects it about π. Reflection leaves all subsequent
cosines unchanged. Each step halves the guaranteed timing tolerance.

For n bits the open tolerance radius is π/2ⁿ⁺¹, meaning π divided by
2 raised to the power n+1. The fastest rate for n positive is 2ⁿ⁻¹.
The pulse timing supplies the information. The fixed rate bank and
timing precision are resources of the construction.

## From writing to execution

The theorem `load` matches the rotated inputs exactly to initial states
of the [periodic feedback model](PHASE_AXIS.md). The theorem `execute`
connects those states to the differential equation and correct later
sampled control for every address and fresh input. The finite settling
time can depend on the realised timing error. Close to a half-circle
boundary, convergence can be slow.

Writing and retention are separate stages. The proof assumes a switch
from fixed unequal write rates to the common natural frequency used
during retention. The [detuned retention theorem](PHASE_DETUNED_AXIS.md)
has narrower initial basins and is not invoked here. The construction
selects relative signs externally and does not derive their selection
from environmental dynamics.

Run `atlas/check-phase-word-load.sh` for [PhaseWordLoad.lean](PhaseWordLoad.lean).
