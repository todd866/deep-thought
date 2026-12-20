# One exact sensor and arbitrarily many noisy ones

Consider a one-sided infinite chain under the [lifted averaging rule](RING_RELAX.md).
Each site updates from itself and the neighbour to its right. The
target profile is fixed and common to all candidate states. Readings
report an angle modulo a turn.

**Exact readings.** Observe site zero from step 0 through step n.
This determines the initial circular phases at sites 0 through n.
For two candidate trajectories write d for the lifted difference.
Their common targets cancel and

    d(i+1,t) = 2 d(i,t+1) − d(i,t).

Whole-turn differences stay whole turns in this reconstruction.
An unlimited exact history at one site determines the entire circular
history. It need not determine the initial lifts.

**Any fixed positive error allowance.** Pick a reference trajectory
and a schedule of finitely many sensor positions per step. The sensors
can move and their count has no uniform bound. There is a family indexed
by every infinite binary sequence that fits one and the same observed
record, namely the reference readings. Each bit selects between two
initial phases 180° apart at a designated site. All initial changes are
at most 180° in magnitude.

For example, with a 1° error allowance, choose the sensor positions
for steps 0 through 7. Starting at step 8, observe **every site forever**.
The construction fits every early reading exactly and stays within
0.703125° of the reference at every site from step 8 onward. There is
one independently selectable initial bit every nine sites in a distant
part of the chain.

## Construction

Use half turns as units. Let S shift to the next site, A = (I+S)/2
and B = (I−S)/2. Choose k so that 180°/2ᵏ is less than the allowed
error. Starting sufficiently far beyond the early measurements, write
blocks of length k+1 containing either zeros or alternating +1 and −1,
starting positive. Apply B exactly k times to form the initial perturbation.

Each block's first position retains its bit. No amplitude exceeds one.
The finite propagation distance protects the early measurements. After
k updates the perturbation is AᵏBᵏ applied to the block sequence.
Since AB = (I−S²)/4, each paired application halves the maximum possible
amplitude. Further averaging cannot increase it.

A message with only L potentially nonzero bits alters at most L(k+1)+k
sites. Infinite messages can require infinite total squared amplitude.
The result needs no unbounded amplitude at any one site.

## Scope

The family is chosen after the early sensor schedule is fixed. It does
not evade all possible schedules simultaneously. The error model asks
whether records can coincide under bounded errors. Independent random
noise and statistical distinguishability are different questions.
The construction uses an infinite spatial domain and dissipative
averaging. A finite ring of fixed size may have nowhere to place the
distant blocks.

The [all-site theorem](RING_WINDOW.md) assumes complete coverage from
step zero. Here losing even a finite number of those early full snapshots
can leave infinitely many initial distinctions unresolved.

[Lean source](RingSparse.lean) proves exact recovery in `cone` and
`oneSite`, the common record in `hidden` and `arbitraryPrecision`, and
finite support in `support`. Run `sh atlas/check-ring-sparse.sh` and
`python3 -B atlas/check_ring_sparse.py`. The independent check covers
288 moving-sensor examples and 3,125 exact reconstructions.
