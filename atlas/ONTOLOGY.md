# What can an AI infer from a physical record?

[Ontology.lean](Ontology.lean) gives different theories one question.
For admissible states X, observation r and proposed answer a,
`Determines r a` means equal records imply equal answers. Equivalently
there exists a decoder on attainable records. This is an existence
result. It gives no algorithm, numerical stability or evidence that the
chosen states exhaust reality. Determination composes across layers.

| Model | Record | What follows |
| --- | --- | --- |
| Phase transport on two paths | Difference of transported phases | Exactly the functions invariant under a common phase shift |
| Coupled clocks | Normalised mode equation for every coupling | Cannot recover which reciprocal bare frequency was used |
| [Memory](META_LOOP.md) | Public register | Cannot recover the response to a fresh probe |
| [Euler shear](SHEAR_RECORD.md) | Complete downstream past | Cannot recover the next transverse sign |
| Dilute homogeneous medium | Extinction per length | Cannot recover the cross section without further data |

## Electromagnetic phase and information

For two paths with common endpoints an electromagnetic gauge change
adds the same endpoint difference to both phase integrals. Their
difference survives. The Lean result works for every additive abelian
group, including angles modulo a turn. In the electromagnetic application
the internal U(1) phase convention is distinct from a spatial coordinate.
See [Tong on connections and phase](https://www.damtp.cam.ac.uk/user/tong/aqm/aqmsix.pdf).
Gauge-equivalent descriptions represent the same physical state.
The two fluid states are physically different. Equal records alone
cannot tell an AI which interpretation applies.

[CERN](https://home.cern/science/physics/standard-model/) classifies
electromagnetism and gravity as long-range. In a simple independent
scattering model the mean free path is 1/(nσ). Changing density n or
the frequency-dependent cross section σ changes the survival of the
direct signal. Lean checks the ambiguity of their product. Scattering
can put information into another direction or into the medium.
[LIGO](https://www.ligo.caltech.edu/page/why-detect-gw) explains why
gravitational waves traverse matter so readily. The [cosmic microwave
background](https://science.nasa.gov/universe/glossary/) illustrates
how electromagnetic transparency can change.

## Clock universality

Take a reversible linear oscillator pair with unit masses and stiffness
matrix [[a²,a√q],[a√q,1]], where a > 0 and 0 < q < 1. This assumes an
evolution parameter and independent copies of the same coupling model.
Writing u = frequency²/a gives u² − (a+1/a)u + 1−q = 0.
The normalised spectrum is unchanged when a becomes 1/a. This
interchanges oscillator roles up to scaling. The lower mode need not
be carried principally by the same component.

[ClockPair.lean](ClockPair.lean) proves the converse for two distinct
settings. If two instruments show an identical squared frequency ratio
between settings, their bare parameters are equal or reciprocal.
The product of the normalised modes is 1−q. The geometric mean frequency
therefore has a universal fractional shift, while the ratio of the two
modes changes within even one device. The latter needs no external
common rate for comparison. A measurement can mimic universality by
discarding a mode ratio. This toy model makes no claim about the
origin of relativistic proper time.

The [build](check_ontology.sh) imports the actual clock, memory and
shear modules. Each row is an inference under specified assumptions.
The physical interpretation of those assumptions remains a separate task.
