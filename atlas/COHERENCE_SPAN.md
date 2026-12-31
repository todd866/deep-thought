# How fast can a tissue make a shared decision?

[Lean](CoherenceSpan.lean) · [Check](check-coherence-span.sh) · [Coherence Time, journal article](https://doi.org/10.1016/j.biosystems.2026.105755)

The article's discussion of neural rhythms asks how many relative timings
fit in a cycle and how much tissue a wave can span. Development suggests a
specific extension. When several regions have to act on the same distinction,
how much of a cycle is actually available to all of them?

## A common window

Consider one passing wave with period T and phase speed v across a length L.
Suppose each site is receptive for a fraction q of a cycle, with 0 < q < 1.
The gate at x for this cycle opens at x/v and closes at x/v + qT.
The first site closes at qT. The last opens at L/v. Every intermediate
gate covers the interval between those times when it exists. The same
argument works for any set of opening times with spread Δ, even if there
is no wave. In this example Δ = L/v. A phase velocity need not be a
speed for sending fresh causal information.

Specify M alternative **actions that this decision must distinguish**.
Two internal histories that require the same local action can share a
label. Suppose a receiver has r ≥ 1 parallel timing channels. Each carries
one pulse in one of k possible non-overlapping time slots of duration
at least δ > 0, with a shared timing reference. Each alternative must be
identified exactly within one common window. The receiver gets no other
clue to the label. The arrival times are the code, and all channels can
use the same slots concurrently.

    kʳ ≥ M                 and            Δ + kδ ≤ qT
    T ≥ (Δ + δ ceil(M^(1/r))) / q.

The first inequality counts distinct words. The second follows by adding
the successive slot widths. Both bounds are attainable in the ideal code.
Use contiguous slots starting at Δ and write labels 0 through M−1 as r
base-k digits (use the only word when k=1). This assumes every combination
of channels can be realised and read reliably. Noise, missing combinations
and further travel of the pulses may raise the cost. For a wave, the same
condition is qλ ≥ L + vkδ with wavelength λ = vT.

For 16 actions and fixed Δ, q and δ, the timing part of the required window is

| Independent channels | Slots per channel | Minimum open time |
|---:|---:|---:|
| 1 | 16 | Δ + 16δ |
| 2 | 4 | Δ + 4δ |
| 4 | 2 | Δ + 2δ |

Three forms of complexity have different effects. Greater geographical
reach can increase Δ. More decisions to distinguish can increase k.
More independent channels can decrease k. An expanding repertoire inside
a cell need change none of these if the action visible to other cells is
unchanged. This is a constraint on a timing protocol, independent of any
probabilistic wait to find a suitable pattern.

## When would this slow growth?

If one serial step of patterning requires one such cycle, its rate is at
most q/(Δ + kδ) in the long run. To bound axial growth as well requires
a further premise. If each completed decision permits at most a length a
of advance, with no other advance, the mean speed is at most aq/(Δ + kδ).
If a changes, a slower clock can instead give larger segments at the same
speed. If one step issues instructions for several future steps, those
steps need their own accounting.

A moving front gives an exact control. Allow each site to read relative to
its own opening. Its available window is qT regardless of x. The
propagation delay remains in the arrival time of the last site, but drops
out of the local period bound kδ ≤ qT. This control supplies local phase
references and relaxes simultaneity. It does not deliver a simultaneous
body-wide decision. A pure travelling phase pattern can also occur without
any site receiving a new instruction from the first.

## What would distinguish the explanations?

The specific prediction of a limiting common window, at fixed code and
gate fraction, is that an increase in the spread of opening times must be
paid for one-for-one in minimum gate duration. Under local phase readout,
the minimum duration has zero dependence on that spread. Compare the
fastest **reliable pattern decisions** separately from change in tissue
length or mass. A scaling claim needs independent evidence for the
receptive phases, timing resolution, accessible channels, required
distinctions and reliance on a common event. A single pulse does not
establish a periodic code. Always operating far above a minimum can hide it.

* [Vandenberg et al.](https://doi.org/10.1002/dvdy.22685) observed a wave
  of hyperpolarisation across the frog gastrula and later spatial voltage
  patterns associated with craniofacial development.
* [Injury-induced electrochemical coupling triggers organ growth](https://doi.org/10.1126/sciadv.aec0687)
  connects electrical and calcium signals with proliferation in larval
  zebrafish fin repair. This is evidence for coupling to growth in a
  particular repair setting. The proposed timing code remains untested.
* In a [zebrafish segmentation clock mutant](https://pubmed.ncbi.nlm.nih.gov/20637625/)
  slower segmentation yielded fewer segments. A [review of the measurements](https://pmc.ncbi.nlm.nih.gov/articles/PMC4832293/)
  reports unchanged elongation velocity. This clock involves gene expression.
* [Matsuda et al.](https://pubmed.ncbi.nlm.nih.gov/32943519/) found biochemical
  reaction speeds that account for species differences in segmentation
  timing in vitro. Any inference from developmental tempo to collective
  signalling must address this cell-intrinsic alternative.

The Lean file checks interval packing, simultaneous coverage, the count
of distinct words, the resulting period inequality, the moving-window
control and three integer thresholds. The ideal base-k construction and
conversion to a growth bound are arguments here. No measurements have
been fitted. The journal text is unchanged.

## Reproduce the check

Use Lean 4.36.0 and a built [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The main Deep Thought Lake project does not require Mathlib. Pass the
separate Mathlib checkout or a Lake project built against that revision.

```sh
sh atlas/check-coherence-span.sh /path/to/mathlib4
```

Expected result is `atlas/CoherenceSpan.lean: 9 public theorems checked`.
The [audit](../models/axioms.py) checks the names and rejects any axiom
outside propositional extensionality, classical choice and quotient soundness.

AI assisted with the formulation, proof scripts and exposition. The scope
is a finite timing model. There is no claim of empirical validation or
priority for the underlying counting argument.
