# A smooth landscape for reversible three-state memory

The [loop model](META_LOOP.md) specified two exchanges. Here they follow
from the same smooth potential. The example uses classical polynomial
monodromy. It assumes a path of internal controls, without a rate,
duration or preferred orientation. It supplies no law choosing that path.

## Geometry

For two complex coordinates z (state) and c (control) set

    P(z) = z³ − 3z,        E(z,c) = |P(z) − c|².

At c=0 the three zero-energy states L,C,R are −√3, 0, √3.
At a simple root the quadratic energy for displacement h is
|P′(z)|² |h|², so the well is locally stable. The only critical values
of P are ±2. Away from them, the three inverse branches form a cover
by the inverse function theorem and properness of the polynomial.

Use two loops based at zero, each traversed once for θ from 0 to 2π.

* A has c = 2−2 exp(iθ). It exchanges L and C.
* B has c = −2+2 exp(iθ). It exchanges C and R.

Indeed P(z)−2 = (z+1)²(z−2). Along the real approach to 2, the left
and middle roots meet at −1. In a small complex neighbourhood the
coordinate (z+1)√(z−2) is regular, and squaring it gives c−2. One turn
exchanges the two signs while the simple root returns. Shrinking the
circle to that small turn with an out-and-back stem preserves the
permutation. Negating both coordinates gives the second loop.

Starting at C, A B A B ends at R, B A B A ends at L and A A B B
returns to C. Every path ends at the same control setting. Unlike a
jump at a disappearing minimum, these changes can occur entirely on
the zero-energy set without a branch collision.

## A sharp error threshold

Every point of either circle is at least distance 2 from both critical
values. Suppose a continuous state path begins and ends in exact wells
and satisfies E < 4 throughout. Interpolate the control path linearly
to P(z) pointwise. The interpolation stays off both critical values
and fixes the endpoints, so the two paths induce the same permutation
by homotopy lifting. This condition bounds the full excursion, not just
its sampled values.

At E = 4 an extra switch is possible during a pause at c=0. The real
segment from C to R has peak exactly 4 since

    4 − E(x,0) = (x²−1)² (4−x²).

A complex detour cannot lower this peak. From C to either outer well,
the real coordinate must pass x²=1. There the absolute real part of
P(x+iy) is 2+3y². Thus the very same model admits zero-cost transport
in potential energy when the control moves and a positive barrier
when it is pinned. This says nothing about the work required to move
the control, kinetic energy, noise or thermal lifetime. The number 4
uses the chosen normalisation.

## Verification and a falsifiable control

[Lean](CubicMemory.lean) checks the fold identities, clearance, wall,
intermediate-value obstruction and attainable bound. The covering-space
argument is on paper. [Python](test_cubic_memory.py) also checks all
three starting states using inscribed diamond loops. Their clearance
is √2 and radial deformation to the circles avoids the critical values.

Newton iteration proposes vertices only. With z and z+δ neighbouring
vertices, expand P(z+tδ) for 0 ≤ t ≤ 1. Its deviation from linear
interpolation is bounded by 3|z||δ|²+|δ|³. The test adds the larger
endpoint residual, bounds complex magnitudes by coordinate absolute
sums and requires a result strictly below 1 using scaled integers.
The rounded outer root differs from the exact one by less than 10⁻⁶.
Joining it along the real axis at c=0 adds residual below 9×10⁻⁶ by
the derivative bound on [−2,2]. A deliberately swapped endpoint fails.

To test this mechanism, vary path shape at fixed winding and compare
all three starting branches. The permutations must persist under the
specified clearance and tracking conditions. At fixed control, a
sub-barrier switch would falsify the model. Observations of three
stable states alone imply neither these exchanges nor metatime.
