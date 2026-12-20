# The coordinate price of preserving phase geometry

For n independent circular phases, preserving every Euclidean chord
distance up to one positive scale requires at least **2n real output
coordinates**. The complete balanced tree attains this minimum for
n = 2ʰ, using 45° at each internal phase above the free bottom level.

The [earlier encoding](BALANCED_TORUS.md) uses n+1 coordinates and
distinguishes every state. For n > 1 it must change some relative
distances. A record can therefore identify the state exactly while
giving a distorted picture of how close states are to one another.

## A finite obstruction

Take the all-ones phase list as origin. For each phase, turn just that
phase by +90° or −90°. These 2n points have squared chord distance 2
from the origin and 4 from each other. Polarisation forces their
displacements from the encoded origin to be nonzero and pairwise
orthogonal. This works even for a nonlinear encoder, without assuming
smoothness. Only 2n+1 input configurations are needed.

## Reaching the bound in the tree

At a 45° split the two children receive the same scalar. Starting at
a = 0, update a to (1+a)/(2√2) at each of h upper levels. Every bottom
phase then has radius (1+a)/2. The output consists of n disjoint planar
pairs with the same radius, so all distances scale by this radius,
which is at least one half.

The [guarded construction](GUARDED_TORUS.md) keeps the scale independent
of an arbitrary incoming scalar. Here the scale depends on the shared
input. The dimension bound concerns exact chord distances, with no
claim about approximate preservation, intrinsic geodesic distance or
the number of physical spacetime dimensions. The elementary Euclidean
lower bound is presented as a formalised argument without a novelty
claim.

[Lean](TightTorus.lean) proves the lower bound for every n and the
matching tree minimum for powers of two. Run
`sh atlas/check-tight-torus.sh` and
`sh atlas/check-tests.sh -p test_tight_torus.py`.
