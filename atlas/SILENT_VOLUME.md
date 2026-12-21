# Erasure inside a volume-preserving system

Add one real coordinate z to the [reversible machine](SILENT_REWIND.md). A program with n states uses B = 4(4n + 1). Each step multiplies z by B. The original eleven coordinates evolve exactly as before, independently of z.

[Lean](SilentVolume.lean) proves that this twelve-dimensional discrete map has a smooth global inverse and preserves Lebesgue measure on the full ambient space. This includes points outside the machine encoding. The proof factors the reciprocal scaling (h,z) ↦ (h/B,Bz) into four shears. The remaining operations are translations conditional on other coordinates and coordinate swaps. Each preserves product measure.

## Two trajectories after an overwrite

Start with a common simulated configuration, zero scratch, two valid history values and an initial difference in z. After k steps the history gap is divided by B^k and the z gap is multiplied by B^k. Their signed product stays fixed. In the one-state overwrite example B is 20.

The extra coordinate can remain exactly zero. A nonzero perturbation there grows exponentially but never changes the simulated tape. The expanding coordinate does not recover the erased bit. That bit survives in the contracting history. The separate global measure proof matters because the paired-gap calculation alone would say nothing about volume away from encoded trajectories.

This gives a counterexample to the idea that an apparent erasure requires ambient phase volume to shrink. The construction deliberately adds a decoupled expanding direction. It gives no bound on energy, confinement, thermal cost or robustness of deep history. No symplectic structure or continuous-time Hamiltonian has been proved.

Run `atlas/check-silent-volume.sh` for the 12 theorem checks and axiom audit.
