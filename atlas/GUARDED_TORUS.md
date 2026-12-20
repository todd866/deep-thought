# Independent phases inside a coupled tree

The [balanced tree](BALANCED_TORUS.md) can suppress different phase
directions by very different amounts. Yet it contains continuous
families of arbitrary power-of-two dimension whose entire geometry
survives at a single scale.

Take n = 2ʰ independently variable unit phases and r ≥ 0. The full
tree has 4n·2ʳ output coordinates and one fewer phase slots. Keep all
but n slots fixed at +1. For every pair of settings z,w, and any
common incoming scalar, [Lean](GuardedTorus.lean) proves

    distance between readings = distance between phase lists / 2^(r+1).

Distances are straight Euclidean chords. The result holds for finite
changes of any size. The cost is redundancy. For r = 0, four real
coordinates per free phase give half-scale distances, regardless of h.

## Why the shared input drops out

Each selected phase sits at the right child of a fixed +1 phase.
The parent sends the real and imaginary parts of (1+a)/2 to its
children. The right child always receives zero, even as a varies.
The left child carries no difference between the two settings.
Every split below the selected phase halves distances. Disjoint
branches add squared distances, which proves the uniform scale.

## A many-state measurement with the right mean

For n ≥ 2 use one negative phase and label the state by its position.
Every pair of readings is √2/2ʳ apart. These n points form a regular
simplex. Expand it by 2ʳ about its centre to give reports √2 apart.
For r ≥ 1 a [symmetric sensor](MANY_SIGNS.md) on these reports has the
correct mean at every input when the correct-to-individual-wrong ratio is

    R = 1 + n/(2ʳ−1).

Equivalently its accuracy is 1/n + (1−1/n)/2ʳ. For 64 labels, r = 1
gives 50.78125% and r = 3 gives 13.8671875%. The report spacing is
unchanged. The model specifies the random readout. The deterministic
tree supplies its geometry and does not by itself generate noise.

Run `sh atlas/check-guarded-torus.sh` and
`sh atlas/check-tests.sh -p test_guarded_torus.py`.
