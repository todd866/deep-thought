# Where does the signal go when a chain averages?

[RingBath.lean](RingBath.lean) extends [sparse sensing](RING_SPARSE.md) to a reversible system. Each site keeps the difference discarded by averaging. The stored differences alone distinguish messages that share a noisy visible record.

## The mechanism

On the integer line, take a visible field x and a fresh input y. Set uᵢ = xᵢ + yᵢ and vᵢ = xᵢ − yᵢ. The next visible value and outgoing detail are

    aᵢ = (uᵢ + vᵢ₊₁)/2
    bᵢ = (uᵢ − vᵢ₊₁)/2.

Adding and subtracting recovers both components with a shift. Each tick consumes one input field and pushes one detail field onto a stack. Both streams are unbounded. The full update is a permutation. The integer line retains the mode crossing site zero. The local quadratic balance is

    aᵢ² + bᵢ² − xᵢ² − yᵢ² = (vᵢ₊₁² − vᵢ²)/2.

With both streams initially zero, the visible field on nonnegative sites follows the original averaging rule. At each site the current value plus the sum of all outgoing details equals its initial value. No neighbouring readings are needed.

## A bit in the history

Choose any reference profile and any predetermined schedule covering finitely many nonnegative sites per tick. Place the first coded block beyond the early sensors' reach. For any k ≥ 2 the construction stores one bit per k+1 sites. Every binary stream agrees exactly with the reference on scheduled readings before tick k. From tick k onwards every nonnegative visible site differs by at most 2⁻ᵏ half turns.

At each block start, subtract the reference detail sum from the coded detail sum. By local recovery, the result is the bit minus the residual visible difference. Thus the same bound that hides the visible signal guarantees separation in the archive (archiveBit). At k = 8, the first eight stored details sum relative to baseline to within 0.703125° of either 0° or 180°. A 90° threshold decodes the bit. These are signed real sums with a known reference.

The visible ambiguity uses bounded error. Exact readings can distinguish the signals. Infinite messages need not have finite squared norm. The model assumes fresh zero inputs and retained details. It proves neither thermodynamic efficiency nor programmable feedback. A feedback test would need to show how reading the retained distinction changes a later response under the same probe.

## Checks

Run `sh atlas/check-ring-bath.sh` for Lean and the axiom audit. Run `python3 -B atlas/check_ring_bath.py` for exact finite-support checks of both inverse directions, quadratic balance and all 32 five-bit messages at k = 8.
