# Independent vacuity probe

**No official ProofPatch run.** On 16 December 2026, the [paper by Che et al.](https://arxiv.org/pdf/2611.01357#page=9) gave no repository URL. Searches for ProofPatch in Lean repositories on GitHub, Zenodo titles and DataCite titles found no matching software release. The DataCite hit was the preprint itself. These checks leave open the possibility of a differently named or privately distributed release.

## Reproduce

From the project root, point the runner at a local Lean 4.36 project with Mathlib and Aesop already built. It reads dependencies without running Lake and uses a temporary directory for the probe.

```sh
python3 baselines/proofpatch-proxy.py /path/to/lean-project
```

The generated file `proofpatch-results.json` includes the Lean version, Mathlib revision, fixture hashes, attempted tactics and per-target outcomes.

## What the numbers measure

For each target in `targets.txt`, Lean opens the elaborated type with `forallTelescope` and replaces the conclusion by `False`. This probe is specific to the monomorphic benchmark statements. An adapter extracts binder names and the original one-line proof from the fixture for replay. The replay must succeed on the unmodified type before its result on the changed goal is scored.

The scored attempts are proof replay plus the five provers named in §4.2 after introducing all binders. They are `simp`, `omega`, `nlinarith`, `aesop` and `decide`. A separate `decide` attempt on the negation checks whether the original premises are jointly satisfiable. Each attempt gets 200,000 heartbeats. The runner rechecks successful declarations together in a fresh file without failed attempts and inspects their axiom dependencies. Only Lean’s standard `propext`, `Classical.choice` and `Quot.sound` are allowed.

An empty result requires a proof of the changed statement. An inhabited result requires a proof of its negation. An unknown result conveys no evidence either way. A proof for a parameterised family can exclude total emptiness without showing that every parameter has an instance.

The paper reports nine automatic provers but names only five in §4.2. Four extra exploratory tactics are logged separately and excluded from the score. This experiment omits random testing, the broader review workflow and every probe except vacuity. The original code, remaining tactic choices, configuration and time limits have not been verified. The results cannot support performance claims about ProofPatch.
