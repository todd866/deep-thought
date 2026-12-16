# Finite parity atlas

This synthetic experiment asks how much a change in gluing can affect the existence of a global assignment. All calculations use the two-element field. The Python checker is independent of Lean and makes no inference about a physical space.

## Reproduce

From the project root, with Python 3.10+ and no third-party packages, run

```sh
python3 atlas/atlas.py --max-dim 4
python3 atlas/atlas.py --max-dim 4 --systems
python3 -B -m unittest discover -s atlas -v
```

The first command writes one JSON record per example. Add `--certificates` to get the supporting simplices as vertex tuples. The second command emits the same problems as Boolean systems. The pair `(case, dimension)` identifies a problem. Each equation requires the XOR of its listed variables to equal its Boolean `rhs`. Names encode sorted vertex IDs. For example, `f0_1_2` acts on `x0_1`, `x0_2` and `x1_2`. A witness lists exactly the variables set to true. An obstruction lists equation names whose XOR is `false = true`.

## What the certificates establish

On a pure finite complex of dimension d, one unknown bit lies on each (d−1)-face. The sum of the boundary bits of each d-simplex must equal its marked bit. In cochain notation this is δx = b. Since the complex stops in degree d, every b is a cocycle.

Elimination over F₂ produces either an assignment x or a d-chain z with ∂z = 0 and ⟨z,b⟩ = 1. The latter precludes all assignments because ⟨z,δx⟩ = ⟨∂z,x⟩ = 0. A separate set-based check replays every certificate. The solver returns one certificate and makes no claim about minimum support. Betti numbers use ordinary homology, βₖ = fₖ − rank ∂ₖ − rank ∂ₖ₊₁, with fₖ counting k-simplices.

## Controls and matched examples

* **Simplex boundary.** One odd facet obstructs a solution on the d-sphere bounding a (d+1)-simplex. Removing any facet allows a solution. Tests cover every marking in dimensions 1–5, each possible single deletion for the one-mark case, and all 64 edge assignments for the tetrahedron.
* **Two covers.** Start with a 3×3 periodic square grid, split each square along the same diagonal and use two sheets. Crossing the horizontal seam either exchanges sheets or preserves them. The former gives one torus, the latter two disjoint tori. In each case mark the same triangle on each sheet. Every vertex lies in six triangles and every edge in two. On the connected cover the two defects can be joined by a path of adjacent triangles. Setting the crossed edges to one solves the equations. On the disconnected cover, summing over one sheet gives a contradiction.
* **Higher degrees.** Repeatedly suspend both complexes, adjoining two new cone points each time. Copy each old mark to the cone with the first apex only. Both spaces are connected from dimension 3 onwards. They retain the same face counts at each dimension, with two facets per codimension-one face. The suspensions have singularities, and their vertex links need not agree. We only claim matching local covering behaviour for the original two-dimensional covers.
* **Fixed topology.** Moving the two marks onto one sheet restores solvability for the separate sheets with unchanged Betti numbers. The relevant datum is the class of the particular b in cohomology.

| Dimension | Shared face counts | Joined sheets, β | Separate sheets, β | Joined witness size | Separate obstruction size |
|---|---|---|---|---:|---:|
| 2 | 18, 54, 36 | 1, 2, 1 | 2, 4, 2 | 12 | 18 |
| 3 | 20, 90, 144, 72 | 1, 0, 2, 1 | 1, 1, 4, 2 | 12 | 36 |
| 4 | 22, 130, 324, 360, 144 | 1, 0, 0, 2, 1 | 1, 0, 1, 4, 2 | 12 | 72 |

Witness size counts true variables. Obstruction size counts equations. The constructions extend dimension by dimension, but enumeration grows exponentially. These small examples test correctness and supply reproducible instances. They give no complexity lower bound for a proof system.

## Lean boundary

Run `./test.sh` from the root to translate these twelve systems into Lean namespace declarations and replay the certificates. [emit.py](emit.py) assigns each codimension-one face a natural number. Each `World` stores a function on natural numbers, so variables outside that finite index set are unconstrained. Counts of assignments refer only to the represented coordinates. The compiler checks each witness by reduction and each contradiction via the general theorem [Worlds.obstruction](../Worlds.lean). The program proving the theorem never invokes the Python solver. The identification of simplices, the topology of the spaces and the Betti numbers are computed outside Lean.

## What else can we infer?

Give each variable a bit position. A mask selects the positions whose XOR is read. For example, the two rows 3 and 6 compare adjacent positions in a three-bit path. Their XOR gives row 5, the difference between the endpoints.

```sh
echo '{"width":3,"rows":[3,6],"rhs":[1,0],"target":5}' | python3 -B atlas/calibration.py
echo '{"width":3,"rows":[3,6],"rhs":[1,0],"target":1}' | python3 -B atlas/calibration.py
```

The first query is fixed at one. The second asks for a single mark, and two compatible assignments give opposite answers. The solver returns one of three certificates.

* `determined` gives an assignment and a mask of source rows whose XOR yields the requested measurement and its value.
* `ambiguous` gives two assignments and their XOR, a change invisible to the observations.
* `inconsistent` gives a source mask whose XOR yields the impossible equation 0 = 1. Checking this first avoids calling any answer unique by vacuity.

[Calibration](../Calibration.lean) proves the criterion in terms of invisible changes. [Suspension](../Suspension.lean) proves a dimension-independent result. Make two cones over every top cell. Give one cone the old right side, the other zero. Each cone reads its own copy of the old boundary and the same new variable on the shared base. Query the XOR of the two copies. Adding the cone equations cancels the shared variable. Conversely any original solution extends by putting zeros on the other copy and on all shared bases. Thus every attainable answer survives, in both directions, through any finite sequence of these lifts. Arbitrary new queries need separate analysis.
