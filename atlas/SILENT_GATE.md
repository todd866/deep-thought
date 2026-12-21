# What a finite record cannot settle

Fix the smooth reversible planar update from [SilentShift](SilentShift.lean) and sample every second step. Use the same smooth scalar sensor at every observation. On the encoded invariant set each step presents two bits. If the first is zero the sensor reports the second. Otherwise it reports 2, hiding the second. The gate sequence is encoded in the initial condition. There is no external schedule. Additive reading errors strictly below one-half preserve the decoded symbols.

For a complete two-sided record, its fibre consists of all encoded initial points producing it. Count the symbols 2 in the window [-n,n) and call that number m. At diameter 16^(-n) in the maximum metric the least number of sets covering this fibre is exactly 2^m. Each 2 leaves one independent bit free.

## Two continuations of every finite observation

Keep the gate bits inside [-N,N) and the second tape everywhere. Set the remaining gate bits all to zero or all to one. Both initial points lie within 16^(-N) of the original point and reproduce the entire observed window. For their respective complete records,

* Opening the gate outside the window leaves only finitely many compatible initial points.
* Closing it outside the window gives 2n − 2N ≤ m ≤ 2n for n ≥ N.

Thus the two fibres have box dimensions zero and one-half. Divide the log covering count by n log 16 and squeeze intermediate diameters between consecutive scales. This limit argument is on paper. [Lean](SilentGate.lean) verifies the sensor, counts, patches, and distance bounds. Run `atlas/check-silent-gate.sh` to check all 15 theorems and audit their axioms.

Any finite sample fits inside a sufficiently large window. Enlarging that window also makes both perturbations arbitrarily small. The two complete records differ. No single fibre is being assigned two dimensions.

## Memory and control

Nine-fourths at a82a4cff, lean/mathlib/Unification/ChainMemory.lean, relates predictive dependence across a current reading to within-group forecast variance under detailed balance. Our construction has no equilibrium measure assumption. Even a large hidden fibre can be observationally inert. To demonstrate programmable memory, specify allowed inputs that write distinct states, a retention interval, and a common later probe that reads the difference. The fixed autonomous example supplies no such input controls.
