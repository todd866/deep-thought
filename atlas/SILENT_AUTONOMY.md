# A smooth autonomous tape machine in five real coordinates

The [two-stack machine](SILENT_MACHINE.md) used external branching. Fix any finite binary tape program. We now compile its transition table into one smooth map on ℝ × ℝ² × ℝ². Once initialised it receives no instructions, time input or external probe results.

The first coordinate encodes the control state as an integer. Each plane holds one stack. Smooth plateau functions select the active integer, while the swapped stack sensors give smooth weights for the two possible top bits. On encoded states exactly one combination has weight one. All others vanish. Each combination has a fixed smooth update, so their weighted sum is smooth everywhere and implements the program exactly on the encoding. The number of terms grows with the program even though the ambient dimension stays five.

[Lean](SilentAutonomy.lean) proves agreement at every finite iterate. Two smooth observations of this same trajectory have sharply different meanings.

* The original pair reads (2,2) at every step for every encoded input.
* The program-specific scalar signal reads 1 exactly when no instruction applies at the current head and control state. It reports present halting, without predicting future halting.

For example, the one-state scan from the previous note can start on a one or on an entirely blank tape. The first run has already halted and the second keeps scanning. The ordinary streams coincide. The signal separates them immediately.

This construction uses exact reals and discrete steps. Deep stack distinctions shrink exponentially. Smoothness alone guarantees neither robust computation nor reversibility of the full map. The result also illustrates why counting real coordinates alone can misrepresent memory capacity. A physical capacity claim would need a precision and noise model.

Run `atlas/check-silent-autonomy.sh` to check all nine theorems and audit their axioms.
