# Six phases can exceed the capacity of three independent pairs

At circumference 50, maximum wrapped distance, feedback distortion
L = 18 in both directions and worst-case error radius 8 per update,
the following bounds apply to the same [memory model](PHASE_CLEARANCE.md).

| Six phases | Protected states |
|---|---:|
| Independent coordinates | At most 64 |
| Three independent pairs, arbitrary coupling within each pair | At most 125 |
| Joint feedback | At least 145 |

The 145-state construction gives 16% more states than the pair limit.
The improvement concerns the feedback law. The upper bounds allow joint
decoding and arbitrary disjoint compact memory regions. A product of three
[five-state controllers](FIVE_PHASE.md) attains 125. The six-phase
maximum remains open here. None of these counts measures energy or
implementation complexity.

## An exact geometric test in every finite dimension

At these parameters, a family of labels is realisable if and only if
its centres can be packed with pairwise wrapped maximum distance at least
304/17. The [earlier spacing bound](PhaseClearance.lean) gives necessity.
The converse is the new step. It works at equality, including seams.

Around each centre use a square or higher-dimensional cube of radius
R = 152/17. The protected core has radius W = 144/17. Let x denote local
displacement, t its maximum absolute coordinate, and clip(a,u) the number
u clamped to [−a,a]. The forward and backward maps inside a patch are

    c(t) = min(8, 152−17t)
    F(x)ᵢ = xᵢ − clip(c(t), 17xᵢ/18)

    b(t) = min(8, (152−17t)/18)
    G(x)ᵢ = xᵢ + clip(b(t), 17xᵢ).

Both fix the boundary and the exterior. The factor shared across
coordinates is computed from the maximum displacement. Within the core
each coordinate contracts by 18, leaving 8/17 units of radius. An error
of 8 brings it at most to W. The two maps are inverse throughout the
patch. Across different patches the sum of the two distances to the
boundaries is at most the separation of the points. Each displacement
is at most 17 times its boundary distance. The triangle inequality
therefore bounds the full distortion by 18 in both directions.

## Explicit centre sets

For N labels and integer vector v, take centres 50 k v/N modulo 50 for
k from 0 through N−1. Only the differences modulo N need checking.

| Dimensions | N | v | Minimum separation |
|---|---:|---|---:|
| 3 | 11 | (1, 2, 4) | 200/11 |
| 6 | 145 | (1, 61, 34, 22, 17, 2) | 520/29 |

In six dimensions every nonzero difference has some coordinate whose
residue lies between 52 and 93 inclusive. The spacing exceeds the
required minimum by 24/493. The three-dimensional count is a lower
bound too. The direct product of a pair and a single axis gives ten.

## Why a joint readout cannot rescue independent pairs

Choose one representative per memory region, minimising the sum of
the numbers of distinct projected representatives over pairs. If six
different projected values occur on one pair, two of their feedback
images are at distance at most 50/3 by the six-point obstruction.
Moving each towards the other by up to eight leaves at most 2/3.
One more feedback step separates them by at most 12, so allowed errors
can bring them together. Make identical choices for identical projected
values and let all other pairs run with zero error. The sum decreases
while all representatives remain in their own regions, a contradiction.
There are at most five values per pair, giving at most 5^m labels for
m independent pairs. Grouping coordinates in pairs preserves the
maximum metric. The proof assumes fixed groups throughout the run.

## Verification

* [CubeMap](CubeMap.lean) proves local inversion, compression, motion and
  distortion. Run `sh atlas/check-cube-map.sh`.
* [PackedPhase](PackedPhase.lean) proves the global equivalence and the
  two constructions. Run `sh atlas/check-packed-phase.sh`.
* [PairBudget](PairBudget.lean) proves the independent-pair bound on
  the product of two-phase tori. Run `sh atlas/check-pair-budget.sh`.

The scripts check 33 new theorems in total. They use the same underlying
torus, noise and distance conventions as the five-state result.
