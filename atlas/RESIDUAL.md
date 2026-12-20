# One collective bit when the memory location is unknown

Keep the [random two-round experiment](SIDE_BIT.md). Start each independent
trial in the same unknown nonzero trit vector. The two hypotheses are
retention and reset, with equal prior probabilities. No site is privileged.

Before seeing the second response, use the second stimulus to predict
which sites would emit label 4 under reset. Record a single bit, the
parity of that count. Compare with the parity of the actual label-4 count.
Guess retention if they ever differ, otherwise guess reset.

**Nine trials are sufficient for at least 75% average accuracy for every
nonzero starting vector.** Eight cannot guarantee it even with the whole
stimulus history, because the [single active site](SideBit.lean) is an
allowed start. This is a worst-case statement across initial states,
averaging over the two hypotheses. Reset never triggers a false alarm.
Retention alone has a lower detection probability than the average accuracy.

The side bit requires access to all second-round input cells. The theorem
prices the recorded bit, leaving the work of computing it unpriced. It
detects retention without identifying the state or locating the memory.

## Counting the cancellations

Each active site flips its label-4 indicator on exactly two of the 25
cells, for either nonzero trit. All second-round cells are individually
and jointly uniform under the [coupled input law](HIGH_ORDER.md).
Multiple flips cancel in pairs. Encoding a match by +1 and a mismatch by
−1 gives a mean of 21/25 per active site. For h active sites the probability
of a parity match under retention is

    p(h) = (1 + (21/25)^h) / 2.

The equal-prior accuracy after T trials is 1 − p(h)^T / 2. The largest
miss probability for h positive occurs at h = 1. With an all-zero start
both hypotheses behave identically.

## Where the geometry forces parity

Restrict every input site to the two diagnostic cells (4,2) and (4,3).
These inputs form the vertices of a hypercube. A trit of 1 at just one
site swaps the response with that of the neighbouring reset input.

Suppose a detector uses a single stimulus bit and the second response.
Require no false alarms under reset and detection of every single-site
swap from (4,3) to (4,2) on this cube. If two neighbours had the same
bit, they would give the detector identical evidence for two opposing
decisions. The bit must alternate on every edge. It therefore equals
parity up to reversal on the cube. This uniqueness uses the stronger
pointwise requirement. The nine-trial accuracy guarantee alone does not
establish it.

[Lean](Residual.lean) proves the count, worst-case guarantee and cube
constraint. [Tests](test_slip_residual.py) enumerate the small systems.
Run `sh atlas/check-residual.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.
