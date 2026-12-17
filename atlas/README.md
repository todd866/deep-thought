# Finite parity atlas

This synthetic experiment asks how much a change in gluing can affect the existence of a global assignment. The original parity tests use the two-element field. The [signed extension](#a-record-that-passes-every-field-test) also checks prime powers. The Python checker is independent of Lean and makes no inference about a physical space.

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

## A record that passes every field test

Suppose a phase changes in quarter turns. Four successive quarter turns return to the start. Two do not. Testing the record over a field can lose exactly this distinction. Even the field with four elements has characteristic two. The cyclic group of quarter turns uses addition modulo four.

[This example](Torsion.lean) has 16 vertices, 51 edges and 36 triangles. Put an unknown number on each increasing edge, negating it on reversal. The sum around each oriented triangle must be zero except for the final two triangles, where it must be one each. Lean proves over any commutative ring that the full 36 equations have a solution exactly when

    4z = 2.

Every field admits a solution. In characteristic two take z=0. Otherwise take z=1/2. There is no solution modulo four, so there can be no integral solution either. The three Lean results concern exactly the emitted system. They do not assert that changing coefficient systems preserves the semantics of a model.

### Where the four comes from

Triangulate a disk with twelve rim vertices, twelve inner vertices and one centre, then identify the rim four times around a three-edge circle. There are three triangles per sector. The quotient has three distinct rim vertices. The inner vertices remain separate, so the triangles remain distinct. This is a mapping cone of the degree-four circle map. It is singular along the glued rim.

Add the oriented triangle equations. Interior edges cancel in pairs, but the three rim edges each occur four times. Writing z for their oriented sum gives the displayed equation. Conversely [the emitter](emit_torsion.py) gives an explicit assignment whenever such a z exists. First copy one rim circulation through the four layers and put the accumulated correction on the spokes to the centre. Then shift one unit between the two final triangles along their shared edge. That last step makes the parity control nontrivial.

Deleting **any one triangle** restores solvability modulo four. The dual graph using only unglued interior edges is connected. Move the charge from each marked triangle along a path to the missing triangle, using opposite boundary signs on each crossed edge. No remaining equation sees a net charge in transit. The tests replay all 36 deletions.

### What the detector checks

[The signed solver](torsion.py) returns either a vector x satisfying Ax=b modulo the requested prime power m, or a vector z with zA=0 and zb nonzero modulo m. It uses a pivot of least prime divisibility in each remaining block, inverts only its unit part, and tracks the row operations. If the common divisor d of the block entries and m fails to divide a right side, scaling that row by m/d yields the obstruction. This handles nonunit pivots without assuming field division. An independent replay recomputes each oriented boundary using the sorted simplex and its orientation sign.

The [tests](test_torsion.py) include all 4,096 two-by-two systems modulo four with right sides. They check parity witnesses and modulo-four obstructions on the disk quotient and its first two suspensions (36, 72 and 144 facets). These higher-dimensional runs are computational checks. The Lean reduction covers the 36-triangle case. Changing the winding to a prime power p^k and the total charge to p^(k−1) hides the obstruction through depth k−1. This follows from the same cancellation and path argument. A fixed field-only battery cannot certify integer compatibility.

Run from the repository root with Python 3.10+:

```sh
python3 -B atlas/torsion.py
python3 -B -m unittest discover -s atlas
python3 -B atlas/emit_torsion.py | cmp - atlas/Torsion.lean
```

The signed Lean file imports Mathlib. Check it with the pinned Lean version and Mathlib on LEAN_PATH using `lean -DwarningAsError=true atlas/Torsion.lean`. The standard parity suite also checks that the emitted source matches the checked-in file.

[Closed manifold control](LENS.md) replaces the singular seam with a lens space, checks every vertex star and restores integer compatibility on a connected double cover.

[One space, no finite repair](TELESCOPE.md) tracks the winding cost of fitting larger compact regions.

[Fluid concentration control](CONCENTRATION.md) tests whether streamline topology and energy balance can bound a critical norm.

[Before an ordered path exists](CLOCKLESS.md) tests what an undirected relation can say about record order.

[Timeless fluid coupling](PORT.md) tests which spectral constraints bound peak speed and what oscillator phase snapshots can determine.

[Unlimited reservoir test](STIFFNESS.md) contrasts near-total hidden energy with local control of concentration.

[Hidden scale coverage](BATH.md) gives a necessary and sufficient condition for uniform L³ control in a static quadratic model.

[Phase readout](PHASE_SLICE.md) separates projection folds from fluid concentration and tests an arbitrary local phase selection.

[Phase averaging and folds](FOLD_READOUT.md) gives a Fourier test for which fixed readouts control concentration.

[Adaptive phase measurements](ADAPTIVE_PHASE.md) tests how many independent combinations may be fixed when the observer selects them locally.

[Hidden collective correlation](BLIND_PAIR.md) separates passing every proper phase test from a bounded joint readout.

[Fluid prediction from a partial record](SHEAR_RECORD.md) gives smooth Euler and viscous controls for a split in observable futures.

[Periodic fluid prediction](SHEAR_ECHO.md) tests a closed Euler flow with a sharp sampling threshold.

[Continuous fluid probes](FLUID_PROBE.md) constructs arbitrary smooth future pulses in a closed shear flow with finite spatial access.

[Small viscosity and prediction](VISCOUS_ECHO.md) tests exact uniqueness against worst-case error for noisy continuous records.

[Fixed-data viscous control](SLAB.md) quantifies prediction error after continuous full-velocity monitoring over more than half a periodic box.

[Global spatial modes](GLOBAL_MODES.md) tests the effect of a drift cap on the accuracy of prediction.

[Reversible memory before a public update](META_LOOP.md) separates path-dependent response, reuse and erasure.

[Cubic memory landscape](CUBIC_MEMORY.md) derives reversible branch exchanges and a sharp pinned-control barrier.

[Boundary twists](CORK.md) compares infinite-order corks with finite branch memory. [Finite-speed writing](WRITE_BOUND.md) tests switching under an overdamped law.

[Shared inference ontology](ONTOLOGY.md) links Lean models of clocks, electromagnetic phase, memory, opacity and fluid records.

[Hidden state and public record](POINTER.md) separates mutual information, causal dependence and energy export.

[Finite precision and collective sign codes](RESOLUTION.md) compares hidden phase choices with robust readout.

[Learning signed constraints](TRIANGLE_LEARNING.md) gives a noisy learner and certificates for the loop information that local checks miss.

[Delayed uncertainty](DELAY_LAW.md) separates predictable output prefixes from permanent closure under XOR.

[Infinite banks with decreasing amplitudes](TAPERED_BANK.md) extends the 42 sign controller to a precise finite budget.

[Critical-radius stretching](STRETCH_BUDGET.md) compares the signed local contribution with a necessary blow-up rate.

[Velocity inversion test](INVERSION_BUDGET.md) derives a cutoff-free necessary lower bound on cumulative asymmetry.
