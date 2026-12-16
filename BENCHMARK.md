# Detecting empty domains in Lean

## Question and scope

Can a checker find a conflict inside a record even when a theorem's proof genuinely uses its conclusion? [Bench.lean](Bench.lean) changes the charge on one tetrahedral face. In both versions the proof adds the first two face equations. Their shared edge cancels. The proof does useful work in either version, but in one version there is no tetrahedron to which it applies.

This is a small, purpose-built diagnostic suite. It was designed and used during development. Several targets share the same conflict. It establishes behaviour on these encodings and cannot estimate prevalence, generalisation or relative speed. No held-out evaluation was performed.

## Observed results on Lean 4.36.0

| Targets | Ground truth | Deep Thought | Anchor | Independent probe |
|---|---|---|---|---|
| live / vacuous | witness / empty | both | both skipped | both unknown |
| flatEven / flatOdd | witness / empty | both | both unknown | both unknown |
| nestedA / nestedB | empty / witness | both | both skipped | both unknown |
| windowA / windowB | witness / empty | both | both skipped | both unknown |
| directA / directB | empty / witness | both | both | both |
| family / bit | witness / witness | both | both skipped | unknown / witness |

“Both” means both expected outcomes were certified. Five empty domains and seven witnesses were the expected results. Adding the four tetrahedral equations cancels each edge twice. The even version has a solution with only BC set. The nested example adds an independent tag that must be true. The numeric windows compare a lower bound with a strict upper bound. The family quantifies over the last face bit, so one working value suffices. It is a control against interpreting a single empty fibre as total emptiness.

* [Anchor](https://github.com/jonwashburn/anchor/tree/5a620746aac775396315b764c63ff39df5fd82af) ran its own `#anchor_json` search with default budgets and no supplied witnesses. The upstream toolchain was 4.27.0-rc1. [The runner](baselines/anchor.py) ports two string-trimming calls in the Plausible parser to 4.36.0. The eight skips were reported as no hypotheses. The chosen interface treats data binders differently from explicit premises. Missing certificates are not wrong answers.
* **No official ProofPatch result is reported.** We could not locate a runnable release. The [independent probe](baselines/proofpatch.md) reconstructs the False-goal experiment in [section 4 of the paper](https://arxiv.org/pdf/2611.01357#page=9) using proof replay and the five named provers out of nine. It omits the other review mechanisms. Its measurements belong to that implementation only.
* The [twelve target names](targets.txt) are fixed. Both baseline runners record SHA-256 hashes for the inputs. The runs used Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Plausible `054b228ce0ac61d767c6e71ba73a24728f191b72`. The toolchains, tactics and budgets are not equalised.

## What is checked

The scanner opens the leading syntactic universal binders of a declaration and replaces the final body with False to form D. It keeps the original binders, including implicit arguments. A certificate of D proves emptiness. A certificate of ¬D constructed by applying a hypothetical refutation to explicit inputs proves joint inhabitance.

For supported nested data records, expansion remembers both constructor arguments and projections. A refutation on the expanded system is applied to the original projections. A positive witness rebuilds the original constructor tree. In both cases a fresh declaration of the original obligation is checked by Lean's kernel in a temporary environment. The transitive axiom check permits only propext, Classical.choice and Quot.sound. [The guard test](tests/Guard.lean) deliberately introduces an isolated false axiom and checks that even an indirect dependence is rejected.

The finite branch uses decidable propositions over at most nine Boolean variables. The arithmetic branch attempts contradiction and omega. Positive search tries natural values 0 through 8 with at most 512 candidate tuples. Expansion has depth and field limits. Other types have a direct contradiction fallback. Unresolved goals, refused certificates and exhausted budgets stay unknown. Closed declarations and those ending in literal False have separate categories. A theorem explicitly written as a negation need not have the same leading binder list as a theorem whose final implication is written out.

Detailed mode greedily removes laws while a smaller conflicting set is certified. A minimal flag requires a checked witness after deleting each remaining law. This is inclusion minimality for the reported set. The witnesses need only repair that subset. For example the independent tag falls outside the nested core. The faster corpus scan omits minimisation. Its unit is a non-private, non-internal theorem constant in an imported module, which can include generated equation lemmas.

This detector and the atlas solve different problems. The former examines arbitrary Lean declarations with limited search. The latter takes explicit binary incidence systems, runs elimination and emits Lean proof obligations. It does not automatically recover a triangulation from a theorem.

## Reproduce the comparison

Use an already built Lean project containing the listed dependencies. The Anchor adapter retrieves four hash-checked source files, or accepts a local checkout via `--source`.

```sh
python3 baselines/anchor.py /path/to/lean-project
python3 baselines/proofpatch-proxy.py /path/to/lean-project
./test.sh --require-baselines
```

The score script verifies matching inputs and fails on misclassified certificates. It does not silently substitute the independent probe for an official release.

## Further evaluation

Freeze the checker before testing independently authored examples. Vary arity, the number of nested records, the size of minimal conflicts, definitional wrappers and implicit parameters. Compare with a direct F₂ solver given known incidence, then charge extraction costs separately. Report skipped and timed-out instances alongside successes. Review every alleged defect with the author. Empty input can be precisely what a theorem intends to prove.

## Interpreting a corpus scan

The scanner counts a name once per project. Several modules can materialise the same generated equation lemma. It retains the first occurrence, records additional module names under `repeated_in`, and refuses to aggregate if their verdicts differ. A missing or out-of-order import fails the run. An individual search that reaches Lean’s recursion or heartbeat budget returns unknown. These controls prevent a partial run from silently looking like a census. They do not establish that an imported build is current.
