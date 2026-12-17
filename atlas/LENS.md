# Local integer solutions on a closed three-manifold

The [fourfold rim example](README.md#a-record-that-passes-every-field-test) has a singular seam. Here the same obstruction occurs on a smooth closed three-manifold. In the triangulation, each vertex link is a sphere. There are **integer** solutions on every closed vertex star. The full record has a solution over every field but no solution modulo four. On a connected double cover its pullback has a global integer solution.

## Geometry and observations

Join two regular octagons, using just their boundary circles. Map the join to the unit sphere in two complex coordinates by sending phases u,v and a join parameter t in [0,1] to (√(1−t) u, √t v). This identifies the join with the three-sphere, with the unused circle collapsed at each endpoint. Simultaneous rotation by two vertices multiplies both coordinates by i. No nonidentity power of this rotation fixes a point. The quotient is the standard lens space L(4,1), using the definition in [Hatcher, Algebraic Topology, Example 2.43](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153). It inherits a smooth structure from the free finite action.

Each tetrahedron joins one edge from each polygon. A vertex has a colour given by polygon and parity, and a sheet index given by half its within-polygon index rounded down. Each tetrahedron contains all four colours exactly once. The action adds one to every sheet modulo four. For each face, subtract the sheet of its least colour to name the orbit. A chain of nested faces gives a simplex of the barycentric subdivision. It is unambiguous after quotienting, because fixing the largest face fixes the subface of any specified set of colours. [lens.py](lens.py) produces 72 vertices, 456 edges, 768 triangles and 384 tetrahedra.

On an increasing edge of the subdivision let w be the change in the sheet of the least colour, represented by 0,1,2,3. The endpoints must be lifted together inside their common face. The difference is independent of that lift. On a triangle, the signed sum δw is divisible by four. Define the observed charge

    q = δw / 4                 b = 2q + δu

where u marks one edge away from the boundary of the disk below. The last term makes the binary observation nontrivial. Seek x on edges with δx=b. This model tracks additive increments around triangles, with no assumption of physical phase collapse.

## Why local checks pass

Every tetrahedron has δb=0 since δδ=0. On the closed star of vertex v put x(i,j)=b(v,i,j), extending by orientation and setting repeated indices to zero. The tetrahedron identity gives δx=b there. [The tests](test_lens.py) check all 72 stars with integer arithmetic. They also check connected two-sphere links by verifying edge incidence, circular vertex links, connectivity and Euler characteristic two.

## A global contradiction in 48 triangles

Cone the first octagon to one fixed vertex on the other circle. Subdivision yields 48 oriented triangles. Their projected sum z has boundary four copies of a single oriented loop γ. The sheet change along γ sums to one, so pairing b with z gives two. A global solution would give

    2 = ⟨b,z⟩ = ⟨x,∂z⟩ = 4 ⟨x,γ⟩.

Conversely, whenever 4r=2, the assignment x=rw+u solves all 768 equations. This proves an equivalence over any commutative ring. In a field take r=0 in characteristic two and r=1/2 otherwise. Modulo four it is impossible. A field with four elements also passes, because its addition has characteristic two.

[Lean](Lens.lean) checks the equivalence for the emitted equations, the universal field result and rejection modulo four. The proof sums the 48 equations explicitly and uses a checked carry identity on every row. Each edge key includes its fixed w and u labels. A separate test checks those labels against the geometry and reconstructs every emitted equation. The geometric identification, neighbourhoods and cover are outside the Lean proof. The construction uses standard lens-space topology and the connecting homomorphism for lifting a modular cocycle. No claim of a new topological invariant is intended.

## One extra sheet restores compatibility

Label a lifted vertex by (v,i) with i a bit. An edge with value w sends i to j=(i+w) mod 2. The triangle rule makes these lifts compatible. On each lifted edge put

    x = u + (w+i−j)/2.

This is integral, and the sheet corrections cancel around triangles. Thus δx=b on the cover. The tests check connectivity, exactly two lifts of every simplex, and all 1,536 lifted equations. The assignment cannot descend unchanged to the base, because that would solve the impossible system. A sheet bit distinguishes the two lifts locally. There is no globally consistent choice of one sheet on the base.

The tests also run the construction at winding 8 and 9, using charges 4 and 3 respectively, with covers of degree 2 and 3. These are computational controls.

## Reproduce

With the repository Lean version and Mathlib on LEAN_PATH, run from the repository root:

```sh
python3 -B atlas/lens.py
python3 -B atlas/emit_lens.py | cmp - atlas/Lens.lean
python3 -B -m unittest discover -s atlas
lean -j1 -DwarningAsError=true atlas/Lens.lean
```

## How many sheets are necessary?

For the same construction on L(m,1), with m≥2 and integer charge c, use two regular 2m-gons, a diagonal rotation by two vertices and the record

    δw = m q,      b = c q + δu.

Choose the same disk z and u off its boundary. Then ∂z=mγ and ⟨w,γ⟩=1. The **minimum degree of a finite cover admitting an integer primitive of b is D=m/gcd(m,c)**. This is a restriction on covers of the observed space, not on every possible encoder.

**Necessity.** On any n-sheet cover, sum the proposed integer increments over all lifts of each oriented edge. Each triangle has n lifts. Their three boundary edges enumerate all n lifts of the corresponding base edges, possibly in unrelated orders. Thus the summed assignment X obeys δX=nb. Pairing with z gives m⟨X,γ⟩=nc. Hence m divides nc and D divides n. This works for disconnected and noncyclic covers as well.

**Attainment.** Write g=gcd(m,c) and r=c/g. Label vertices upstairs by a sheet index i modulo D, using representatives 0 through D−1. Across an edge advance from i to j=i+w modulo D. Each triangle closes because D divides m. On every simplex, the sheet at any single vertex determines a unique consistent lift of all its vertices. This is a cover and the loop γ advances by one sheet, so it is connected. Its integer primitive is

    x = u + r (w+i−j)/D.

The vertex differences telescope and r m/D=c. The construction includes the zero-charge case D=1. Negative charges reverse the signed contribution.

**Fixed dimension, unbounded sheet information.** For k≥1 take m=2^(k+1) and c=2. All vertex stars still have integer solutions. Every field still works, using u alone in characteristic two, or x=u+w/2^k otherwise. Yet the minimum cover has exactly 2^k sheets. Distinguishing the lifts of one basepoint by a fixed-width binary label therefore requires k bits. This varies the manifold and the record size while holding dimension three fixed. It does not put unbounded complexity in one fixed finite record.

| Winding | Charge | Minimum sheets | Base triangles | Lifted triangles |
|---:|---:|---:|---:|---:|
| 4 | 2 | 2 | 768 | 1,536 |
| 8 | 2 | 4 | 1,536 | 6,144 |
| 16 | 2 | 8 | 3,072 | 24,576 |
| 8 | 4 | 2 | 1,536 | 3,072 |

The control at winding eight fixes the space and changes the charge. It halves the necessary sheet count. A coefficient check and a sheet check answer different questions. For example, at winding sixteen with charge two the failure is already visible modulo four, yet two sheets do not repair it.

[CoverDegree.lean](CoverDegree.lean) proves the transfer over arbitrary finite edge-incidence permutations, divisibility given the chain certificate, the lifted triangle calculation and the field formula for every k. It uses natural numbers for nonnegative charge in the divisibility theorem. The signed extension follows by taking absolute values. The lens-space geometry and construction of the chain certificate are mathematical arguments above and executable checks for the tested cases. [minimum_cover](lens.py) constructs and verifies the lifted integer primitive. [Tests](test_lens.py) compare the sheet count against the first n with m dividing nc and count the lifts of every simplex.
