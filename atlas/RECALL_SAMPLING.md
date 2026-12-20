# How much hidden history can a single sensor recover?

In the [pulse family](PULSE_RECALL.md), every history leaves velocity 1.
Take n independent copies with shape parameters cᵢ in [−3,3]. After a known
common drift d, each position is 3/2 + d + cᵢ/30. Switch on a harmonic
restoring force for each mode and observe only the sum of velocities.

    Y(t) = Σᵢ [cos(ωᵢt) − ωᵢ(3/2 + d + cᵢ/30) sin(ωᵢt)].

**Exactly n scalar observations suffice and are necessary** for guaranteed
exact recovery on the grid ωᵢ = iπ/(n+1), i = 1,…,n. One sensor reads a
single evolving system at times 1,…,n. Every mode starts with identical
velocity, so even n separate velocity meters at time zero would tell us
nothing about the shapes.

[Lean proof](RecallSampling.lean) checks the following steps.

* The trajectory satisfies the oscillator equation and starts at the
  previous model's endpoint. Subtracting two signals cancels the drift.
* The sine recurrence eliminates one mode at a time. Distinct cosines
  and nonzero sines suffice to separate all shapes. The grid meets both
  conditions for every finite n.
* For any m < n real sampling times the linear response has a nonzero
  kernel vector. Scaling it into the admissible box gives a second history
  with the same readings as the all-zero shape.
* For a deterministic adaptive observer, take the times it chooses on
  the zero history. The same twin matches every reading there. Induction
  forces the observer to choose exactly those times on the twin as well.

This is an observability calculation for a specified linear measurement.
It counts exact real samples, not bits. The lower bound allows arbitrary
sampling times but assumes passive measurement and a fixed observation
budget. Unknown drift can be confounded with a common shift of all shapes.
The model uses independent modes with an externally switched restoring
force. It does not derive frequency selection or establish noise stability.

The [numerical tests](test_recall_sampling.py) implement sine inversion
through n = 64 and exhibit twins separated only at sample n among the first
n readings. At ω = π every integer sample misses the shape, while a
half-time sample separates it. The last example illustrates why a record
depends on the timing of observations as well as their number.

Run `sh atlas/check-recall-sampling.sh` and
`sh atlas/check-tests.sh -p test_recall_sampling.py`.
