# Two distances determine the 145-state register's symmetries

Of the 10,440 unordered pairs of centres, 290 suffice to certify that a
map preserves every distance. Compare each label with the labels 8 and
16 steps ahead. If every absolute distance change is less than 10/29,
the map is exactly one of the [580 commands](TWIST.md). This holds
even without assuming that the map is one-to-one.

Since `orbit k = 50kv/145 (mod 50)`, pairwise centre distances are integer
multiples of grid unit `10/29`, so error strictly below `10/29` forces exact
lengths on checked edges. In grid units, step 8 has length 53, realised mod
145 only by `±8` and `±9`, forcing every step-8 image increment into
`{±8, ±9}`. Step 16 has length 62. Unequal consecutive increments give
distance 0 or 61, forcing consecutive increments to coincide. Because 8
generates mod 145, the increment is constant, matching `8a` for one of the
four multipliers `a`.

The strict threshold is sharp for these 290 comparisons. Multiplication
by 38 modulo 145 is a permutation with inverse multiplication by 42.
It changes lengths 53 and 62 to 52 and 63 grid units respectively.
It lies outside the command family.

This tests maps between exact centres. The threshold concerns changes
in pairwise distance, distinct from the radius 8 allowed for disturbances
during feedback. The example makes no claim that a physical controller
implements multiplication by 38.

[Lean proof](Rigid.lean) · [Verification script](check-rigid.sh)
