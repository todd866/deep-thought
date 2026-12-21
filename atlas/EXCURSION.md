# Timing can protect a stored rule

Consider the [cubic cell](MAJORITY_PROGRAM.md) during retention. Start at
+3 and apply a disturbance u on each update. The two repeating inputs

    −1 +1 −1 +1 −1 +1
    −1 −1 −1 +1 +1 +1

have identical six-sample histograms, mean, peak and mean square. The
first preserves the positive sign at every step. The second gives a
negative state on step three. This is already a wrong read. Later recovery
would not restore the guarantee of correct reads at every step.

## A sharp bound on cumulative disturbance

Write u(n) = q(n+1) − q(n). A constant offset in q changes nothing.
For D ≥ 0, **every** sequence with q in [0,D] preserves strict positivity
at every finite step if and only if D² ≤ 3. Equivalently D bounds the
absolute sum of the disturbance on every contiguous time interval.
Indeed, subtract the infimum from the partial sums to obtain such a q.

The proof maintains x(n) > q(n). On [0,√3] the free response f(q) ≥ q,
and f is strictly increasing up to 3. Adding the next difference preserves
the strict inequality even after clipping. At equality D = √3 there need
be no uniform positive margin. For any larger D, wait until the free
response approaches √3 from above, then drop q from D to zero in one
step. This defeats positivity. The threshold is sharp over the whole class,
and some individual signals with larger excursions can still be safe.

For a saturated negative cell use D−q and odd symmetry. Applying the
argument to each cell preserves the entire two-input program. Saturation
is an explicit preparation assumption. The earlier write theorem alone
only guarantees magnitude at least one.

## Many hidden oscillators

For q = Σ wⱼ zⱼ with nonnegative weights and arbitrary coordinates in
[0,1], the exact worst-case criterion is (Σ wⱼ)² ≤ 3. The necessity proof
aligns every coordinate for a single drop. For actual sampled sinusoids

    u(n) = Σ Aⱼ cos(n ωⱼ + φⱼ)

with nonnegative amplitudes and 0 < ωⱼ < 2π, a sufficient condition is

    Σ Aⱼ / sin(ωⱼ/2) ≤ √3.

The Lean theorem uses Aⱼ = 2 bⱼ sin(ωⱼ/2), bⱼ ≥ 0. Each mode is the
difference of successive values of bⱼ[1 + sin(n ωⱼ + φⱼ − ωⱼ/2)].
The bound holds for every initial phase, with no independence assumption.
It is conservative for constrained phases. For example perfectly opposed
equal modes cancel even at arbitrarily large amplitudes.

The earlier 1/12 bound controls arbitrary per-step inputs including
persistent bias. These two guarantees cover different classes of inputs.
All constants belong to this discrete model. No energy law, physical
frequency scale or universal dependence on dimension follows.

[Lean source](Excursion.lean) includes the barrier, sharpness, periodic
pair, program, population and sinusoid proofs. Run
`sh atlas/check-excursion.sh` from the repository root.
