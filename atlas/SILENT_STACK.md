# A writable memory behind a constant reading

[SilentGate](SILENT_GATE.md) left the hidden bits in the initial condition. Here an operator chooses them one at a time. Start at (4/5, y) with any y in [0,1]. Run the same smooth reversible tick, then translate the second coordinate by 3b/4 for input bit b. On this interval the net update is

    y ↦ y/16 + 3/16 + 3b/4.

Each fixed input gives a smooth globally invertible plane map. The ordinary sensor reads 2 at every completed write, including the initial state. A zero input requires no translation, so waiting n full ticks simply stacks n zeros.

Swap the coordinates for a second view through the same sensor. It reads 1 for a top zero and 2 for a top one. Use that bit to undo the translation and run the tick backwards. Repeat for the known word length. This returns the entire word newest first and restores the exact starting state, even when y was unknown. The decoder needs the length and access to the second view.

Two initial y values subjected to the same n writes end up a factor 16^(-n) closer. In particular, changing one bit and then writing n identical subsequent bits in both runs leaves a gap of (3/4)16^(-n). At half this gap, bounded state errors can bring both states to their midpoint. No decoder can then guarantee recovery. This midpoint argument is a consequence of the verified attenuation formula.

[Lean](SilentStack.lean) verifies 12 theorems via `atlas/check-silent-stack.sh`. Exact real arithmetic allows arbitrary finite depth. The construction demonstrates controllable storage in two coordinates. It assumes external control and makes no claim of universal computation, spontaneous biological memory or unlimited physical precision.
