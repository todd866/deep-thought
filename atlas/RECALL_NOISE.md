# One continuous record can fit a whole block of histories

The [exact sampling theorem](RECALL_SAMPLING.md) recovers every pulse
shape on the grid of n frequencies jπ/(n+1). Now allow an unknown additive
error of magnitude at most ε at every instant. Which slow modes can vary
over their entire allowed ranges while sharing one recorded trace?

Let a = π/(n+1). Vary the first r ≤ n shapes independently over [−3,3].
All remaining modes contribute a common background. The reference trace
uses zero for every varied shape. Departures from this trace are

    −Σⱼ cⱼ ja sin(jat)/30,    j = 1,…,r.

[Lean](RecallNoise.lean) bounds the required uniform error.

* **Sufficient** — ε ≥ a r(r+1)/20. Summing the individual amplitudes
  bounds the deviation at every real time. The same reference trace works
  for the full cube, including all 2ʳ extreme sign patterns.
* **Necessary** — ε ≥ a(r+1)(2r+1)/60. At t = π/(2ra), the two opposite
  corners have all modes reinforcing. The sine chord bound gives a
  separation of at least twice this quantity. No candidate record can
  be closer than half the separation to both corners.

For one mode the bounds coincide at a/10. At fixed positive ε the maximum
fully hidden prefix grows on the order of √n as the frequency grid gets
denser. The slowest frequency decreases with n. Dimension alone does not
imply this scaling.

## A sharp example

With n = 3,141 and ε = 0.001, exactly four initial modes can vary across
their entire ranges together. Even observing continuously forever cannot
guarantee distinguishing the 16 corner histories. For five modes, the
two opposite corners cannot share one record. Other pairs can still be
ambiguous. The theorem applies at any common drift and with any unchanged
background.

The quantifiers matter. For each history there can be a different bounded
error producing the same trace. No independence, zero mean, or stochastic
noise law is assumed. This is a worst-case statement about a velocity sum.
Measuring positions or changing the dynamics would change the problem.

Run `sh atlas/check-recall-noise.sh` for the proof and axiom audit.
Run `sh atlas/check-tests.sh -p test_recall_noise.py` for numerical checks.
