# A finite list of tests for an infinite symmetry

On 26 December 2026 we independently built and replayed
[hzyhhzy/large-cardinal-research at ce8815d](https://github.com/hzyhhzy/large-cardinal-research/tree/ce8815d693b7dce7d189838322ba837a82caf4f7/berkeley).
The [earlier draft](https://github.com/hzyhhzy/large-cardinal-research/blob/ce8815d693b7dce7d189838322ba837a82caf4f7/berkeley/Proof.md)
excluded two Berkeley cardinals. The [two-map proof](https://github.com/hzyhhzy/large-cardinal-research/blob/ce8815d693b7dce7d189838322ba837a82caf4f7/berkeley/No-Berkeley.md)
excludes even one proto-Berkeley ordinal in ZF.

## Where the strength comes from

The [standard definition](https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf#page=12)
asks, for a fixed ordinal δ and **every** transitive set M containing δ,
for an elementary map of M into itself that first moves an ordinal
below δ. Transitivity means that members of members of M are also in M.
Elementarity preserves the truth of every first-order membership formula
when its parameters move with the map. The map need not be onto.

The universal quantifier lets the proof build a specially chosen test
domain. The map must respect equality, membership, elements belonging
to no member of the domain, and unordered pairs. These are four fixed
formula tests over all appropriate arguments. A rich structure and a
countable sequence of ultrafilters do much of the work. Four individual
measurements would be a very different assertion.

In the draft's notation, two maps d and e agree below δ and disagree
higher up. Among the maps t passing the constructed tests take one
whose first moved ordinal c is least. The tests make d(c) definable
from parameters fixed by r = e(t), so r fixes d(c). But c < δ, so

    r(d(c)) = r(e(c)) = e(t(c)) > e(c) = d(c).

This is a contradiction in the proposed property. The argument leaves
other notions of large cardinal to separate investigation.

## What the replay establishes

In [Verify.lean](https://github.com/hzyhhzy/large-cardinal-research/blob/ce8815d693b7dce7d189838322ba837a82caf4f7/berkeley/lean/Verify.lean)
the target is a closed sentence. One theorem establishes its truth
in every model of the encoded ZF axioms. Another uses a formalised
completeness theorem to establish the existence of a finite tableau
derivation in that calculus. The repository does not print that tree.

We checked the definitions in Embeddings, Responses, Axioms and Single
against the stated claim. Lean's Classical.choice is available to the
outside reasoning about models. The encoded ZF axiom list omits Choice.
The four tests follow from elementarity and suffice for the obstruction.
This was a source check and kernel replay, not a full independent
foundational audit or a priority assessment.

Reproduction used a clean source directory at the revision above,
the official Linux x86-64 Lean 4.33.1 release and
`python3 -IB check.py --replay` in berkeley/lean. All 39 modules
built, and leanchecker --fresh Verify succeeded. The release archive
SHA-256 matched GitHub's published digest
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.

## Relevance to Deep Thought

A useful question for a family of allowed recorders is whether, for
each candidate hidden symmetry, we can construct a recorder that forces
a particular distinction to survive. This differs from asking for one
fixed recorder that reconstructs every hidden state. The [two lights
on a reversible reader](KNOT_ARROW.md) illustrate the role of the chosen
observable. A set-theoretic embedding and a reversible physical update
have different requirements. Neither a thermodynamic arrow nor any
physical premise follows from this set-theoretic obstruction.

## Local verification transcript

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
[1/39] FirstOrder
[2/39] Def
[3/39] DefTac
[4/39] Sets
[5/39] Ordinal
[6/39] Embeddings
[7/39] Compilation
[8/39] Models
[9/39] Axioms
[10/39] Tableau
[11/39] Agenda
[12/39] Saturation
[13/39] Countermodel
[14/39] Derivation
[15/39] Control
[16/39] Recursion
[17/39] Omega
[18/39] TransitiveHull
[19/39] Responses
[20/39] KetonenBase
[21/39] Rank
[22/39] Ketonen
[23/39] Arena
[24/39] Action
[25/39] Thin
[26/39] Candidates
[27/39] Lower
[28/39] Upper
[29/39] Conclusion
'Bk.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.at_most_one_berkeley_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.no_limit_club_berkeley' depends on axioms: [propext, Classical.choice, Quot.sound]
[30/39] Fragment
[31/39] Sentence
'Bk.ModelsZF.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.ModelsZF.no_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
[32/39] Escape
[33/39] ThinHeights
[34/39] LocalRows
[35/39] Landings
[36/39] TwoMaps
[37/39] Single
[38/39] FiniteNames
[39/39] Verify
Bk.zf_proves_no_proto : Bk.ZFProves Bk.Test.singleSentence
'Bk.zf_proves_no_proto' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.zf_proves_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.zf_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
Bk.zf_entails_no_proto : Bk.ZFEntails Bk.Test.singleSentence
'Bk.zf_entails_no_proto' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.ModelsZFAxioms.no_proto' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.ModelsZFAxioms.no_berkeley' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.ModelsZFAxioms.no_club' depends on axioms: [propext, Classical.choice, Quot.sound]
Bk.zf_entails_obstruction : Bk.ZFEntails Bk.Test.sentence
'Bk.zf_entails_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.ModelsZFAxioms.at_most_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.ModelsZFAxioms.no_limit_club_berkeley' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.Audit.finite_iff_ZF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.Audit.finite_iff_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.Audit.finite_iff_proto' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.Audit.reduction_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.Audit.finiteZF_no_relFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bk.Audit.finiteZF_no_proto' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying Verify with --fresh
All checks passed.
```
