# Deep Thought

**How much of a mathematical world can you change without changing what any one observer sees?**

Deep Thought studies the high-dimensional topology of mathematical structures. It sits alongside [nine-fourths](https://github.com/todd866/nine-fourths) (physics) and [42](https://github.com/todd866/42) (arts and social structures). The name comes from Douglas Adams. An answer can be perfectly correct while the question still needs work.

We study two kinds of object side by side. One is a mathematical description of a system we observe. The other is a deliberately altered construction that keeps some of the same local laws. We ask which observations distinguish them, which choices of labels are arbitrary, and which collections of local descriptions can coexist.

## An experiment in four dimensions

Take two copies of a triangular grid. At one seam, either exchange the sheets or stay on the same sheet. Suspend the resulting complex twice. Mark the same two 4-simplices in each construction. Give every tetrahedral face one bit. Each 4-simplex demands odd boundary parity if marked and even parity otherwise.

| Property | Exchange sheets | Preserve sheets |
|---|---:|---:|
| Connected | Yes | Yes |
| Face counts, dimensions 0 through 4 | 22, 130, 324, 360, 144 | 22, 130, 324, 360, 144 |
| Betti numbers over F₂ | 1, 0, 0, 2, 1 | 1, 0, 1, 4, 2 |
| Global assignment | Exists | Impossible |
| Certificate | 12 bits set | 72 equations cancel to 0 = 1 |

The difference is **where the two defects can cancel**. With the seam closed on each sheet, one can sum the equations on one suspended sheet. Every variable occurs twice and exactly one mark survives. Moving both marks to that sheet restores consistency without changing a single Betti number.

The suspensions are singular. Their face counts match, but some vertex links differ. [The atlas](atlas/README.md) describes the construction and controls. Python builds the complexes and computes homology. Lean checks the resulting incidence equations, assignments and obstructions. The translation from a triangulation to those equations is tested separately.

## Three ways to explore

| Question | Start here |
|---|---|
| Can local labels agree globally? | [Worlds.lean](Worlds.lean) proves cancellation and invariance under changes of labels. [Conventions.lean](Conventions.lean) connects partitions, gluing and reversible two-phase dynamics. |
| Can every finite test pass even if no global object exists? | [Tower.lean](Tower.lean) proves an exact criterion for a countably infinite family and shows what changes when the state space is completed. |
| Does a Lean theorem have any inputs? | [DeepThought.lean](DeepThought.lean) examines elaborated binder types, opens nested structures, and checks certificates for witnesses or contradictions. [The benchmark](BENCHMARK.md) compares approaches on matched examples. |

The [research programme](PROGRAMME.md) distinguishes mathematical possibility, dynamical selection and the emergence of a code. The last two are open questions.

## Reproduce

With Lean 4.36.0 through Elan and Python 3.10 or later, run from the repository root.

```sh
./test.sh
python3 atlas/atlas.py --max-dim 4 --certificates
```

The core uses Lean and the Python standard library. The test script checks the proofs, exercises the detector, runs six groups of atlas controls and three scanner regressions, generates twelve Lean examples in `.build/Atlas.lean` and checks them. Inspect `.build/results.json` for the five conflicting sets of laws and seven positive controls. A normal Lake build covers the library alone.

To read a trusted, already compiled Lean project with a matching toolchain, run the following after building that project in its own checkout.

```sh
python3 scan.py sample /path/to/lean-project --only MyLibrary
```

The scanner imports compiled modules, which can run code. Use only trusted projects. It writes to `private/sample.json` here and leaves the target alone. A result concerns the imported snapshot. The report records object hashes and flags missing objects and source files newer than their objects. A clean timestamp check cannot establish build provenance.

## What a result means

For the outer telescope of `∀ x, H x → C x`, the detector asks whether it can prove `∀ x, H x → False` or exhibit arguments that refute that claim. It never needs to inspect how the original proof was written. A theorem over an empty domain remains valid. Intentional impossibility theorems are useful.

A witness establishes one joint input. It leaves open whether every parameter value works, the conclusion is informative, the formalisation captures its intended meaning, or a physical system ever reaches that input. Failed search is **unknown**.
