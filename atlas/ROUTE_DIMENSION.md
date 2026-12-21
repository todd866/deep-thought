# How much history can survive a return?

Fix an initial preparation, a set of possible routes, a visible reading v
and a family of later yes-or-no probes. Count the largest number of probes
for which every combination of answers can be reached along routes ending
at v. Call this the route dimension for that experiment. Use infinity when
there is no finite bound. This is a shattering criterion, a form of VC
dimension on the set of probes. It measures independent binary distinctions
relative to the allowed observations. It need not agree with spatial,
manifold or Hilbert-space dimension.

## Two visible contexts and n hidden bits

Start with every bit clear. The visible bit flips on each crossing. During
excursion i either toggle hidden bit i or leave it alone. Return by a plain
crossing. Every route gives the identical visible history 0,1,0,1,0,…,0.
After n excursions, all 2^n hidden words are possible. The probe for i XORs
hidden bit i into the visible bit. Applying the probe twice restores the
state. Every crossing is also its own inverse. A plain return after a
toggle is a different operation from undoing the toggle.

Lean proves the dimension is exactly n. There are n independent probes.
Any memory that predicts all answers to k independent probes needs at
least 2^k states. Since the n hidden bits already suffice to predict
every state-based probe at this reading, k cannot exceed n. The bound
assumes exact answers, with no other route information available to the
predictor. The controller supplying the toggle choices can retain that
information separately.

## Determinism, history and choice

For any fixed protocol and yes-or-no outcome, a deterministic predictor
from the present visible reading exists exactly when all compatible routes
to that reading agree on the outcome. Lean checks this equivalence. The
example fails the test for every individual hidden coordinate. A retained
distinction can thus influence a later deterministic operation. This
models path-dependent memory. Persistence under noise and a physical
hysteresis law would require additional assumptions.

The route choices are inputs. A deterministic tape could supply them. An
agent could also be allowed to select them. The construction supplies no
selection law and cannot settle free will. Fixing the inputs fixes the
entire trajectory. Reversibility alone does not produce memory. Following
every toggle by its actual inverse erases all route distinctions here.

[Lean](RouteDimension.lean) checks the capacity bound, the prediction
criterion, reversible probes and crossings, and the construction from
individual excursions. Run atlas/check-route-dimension.sh and
python3 -B -m unittest atlas.test_route_dimension.
