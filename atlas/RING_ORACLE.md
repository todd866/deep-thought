# What can hidden history control?

[RingOracle.lean](RingOracle.lean) adds a reversible probe and an addressable edit to the [averaging chain](RING_BATH.md). The same state can be indistinguishable under one observation and decisive under another.

## Read

At block start N+j(k+1), sum the first k outgoing details and subtract the corresponding reference sum. Call this signed difference D. After w more ticks those same details occupy stack positions w through w+k−1. The width stays fixed even after an arbitrarily long wait. Tracking the position requires knowing w.

The invariant is |D − bit| ≤ 2⁻ᵏ. A threshold at 1/2 therefore tolerates any aggregate additive error e with |e| + 2⁻ᵏ < 1/2. The probe flips an external Boolean precisely when the noisy threshold is exceeded. For a fixed reader, applying the probe twice restores the entire state. The chain is untouched on each read.

For any positive visible tolerance and any aggregate read tolerance in [0,1/2), readOnlyFamily supplies a common layout for every bitstream. The early sensor schedule must be predetermined and finite per tick on nonnegative sites. After k ticks all nonnegative visible sites fit the reference. The archive reader has a separate observation channel.

## Edit

Add 1 − 2D to one archived entry at the chosen address. This reflects D to 1 − D. It preserves the error magnitude around the complementary bit. All other addresses retain their values. The operation is its own inverse. The edit theorem returns the same invariant after any further wait, so the robust read theorem applies again after repeated edits.

The silent theorem is exact. Edited and unedited trajectories agree on every visible site for every subsequent tick, since outgoing details never feed back into averaging. Thus no increase in precision on that channel can detect this intervention. This differs from the initial encoding, which only hides within bounded visible error.

## Scope and verification

The added controller needs direct archive access, a reference, addressing and exact writes. The model provides no autonomous learning rule or energy budget for those operations. Reversibility of the edit does not imply preservation of the chain's quadratic norm. Infinite storage is idealised.

Run `sh atlas/check-ring-oracle.sh` for the Lean axiom audit and `python3 -B atlas/check_ring_oracle.py` for 32 five-bit words, ten edits per word with intervening ticks, both input probes and both error signs. At k = 8 the test uses ±126/256 half turns of aggregate error and checks restoration of addressed entries.
