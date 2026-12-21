# Seven-step chords cut the symmetry test to 168 pairs

The [290-comparison test](RIGID.md) can be reduced to 168 comparisons.
Check all 145 step-8 edges and 23 step-56 chords starting at labels
`48j` (mod 145) for `j = 0..22`. A map of centres passes exactly when
it is one of the [580 commands](TWIST.md). Passing means that each
checked distance changes by strictly less than `10/29`.

Grid unit `10/29` forces exact widths 53 on step-8 edges and 72 on
step-56 chords. Width 53 restricts each step-8 increment to `±8` or
`±9`, written `17a+b-9` for bits `a,b ∈ {0,1}`. A seven-step sum
`17A+B-63` (counts `A,B ∈ {0..7}`) has width 72 precisely when both
counts are 0 or 7, forcing seven identical steps.

The 23 windows start six steps apart, sharing one edge with the next.
Thus the first 139 increments coincide. The cycle returns to its start
after 145 steps. The displacement over the final seven steps must
therefore equal minus 138 times the common increment, equivalent to
seven times that increment modulo 145. The last chord follows for free.
Its window shares the 139th edge, so the six remaining increments agree.

The strict threshold is sharp. The permutation that multiplies labels
by 38 changes every checked distance by exactly one grid unit and
falls outside the command family. The minimum number of checks remains open.

[Lean proof](Seven.lean) · [Verification script](check-seven.sh)
