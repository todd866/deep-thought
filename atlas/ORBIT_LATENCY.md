# When an infinite array can replace feedback

A single sequence of binary choices drives an array of oscillators with
periods 3, 5, 7, 9, 11, … . Every move adds a known drift to the phase
vector and either adds one more step to every oscillator or leaves it at
that drift. The initial phases are known. We want the exact trajectory
from one binary measurement of the current state per move.

**Every fixed nonempty finite selection of oscillators eventually needs
feedback. A preprogrammed reader can recover the entire history of the
infinite array by measuring just one oscillator per move.**

At move t, sample coordinate t, whose period is 2t+3. Subtract the known
initial phase and accumulated drift. The residue equals the number of
extra steps because this count lies between zero and t. Report its parity.
Each change of parity marks an extra step. The first comparison uses the
known initial count of zero. Theorem oneCoordinate verifies the exact
reader. It needs an external move index, access to progressively larger
periods and an exact binary phase test. The output is binary even though
the complexity of the observable can grow.

For any finite selection the product of its periods is odd and returns
every coordinate to its starting residue. The actual first return is
the least common multiple. At the return an odd cycle forces a collision.
Theorems finiteReturn and noFiniteReader allow arbitrary joint binary
questions about the selected phases, changing on every move. The two
choices always have distinct effects in each selected coordinate, so
recovering even one coordinate's history would recover all choices.

## General criterion

Let G be any additive commutative group, with current state x and possible
successors x+b and x+b+δ for nonzero δ. For a positive delay D the sensor
at move t knows the time, initial state and answers through max(0,t−D).
It may ask any binary question about the current phase. It has no other
memory of the hidden trajectory. The decoder can use the infinite record.

OrbitLatency.criterion proves that a lossless reader exists exactly when

    k • δ ≠ 0 for every positive odd k ≤ D.

The common drift b drops out. If the order of δ is odd, the first failing
delay equals that order. For even or infinite order openLoop proves a
single preprogrammed schedule suffices. This is an existence theorem
for exact mathematical observables. It makes no general claim of efficient
or continuous implementation.

The proof has two parts.

* Subtract the drift since the last decoded anchor. The difference is
  i • δ for some i between 0 and D. If two such counts disagree in
  parity, their equality would give an odd return. The reader can
  therefore recover count parity. Consecutive candidate counts have
  opposite parity. Theorems parity, unique and works formalise this.
* At an odd return k ≤ D, the question at move k has no previous answers
  available. Around the cycle, two adjacent states must give the same
  bit. Arrange the same first k−1 moves to reach their common predecessor.
  Swap the next two moves. The paths differ at k and agree everywhere
  else. Theorem obstruction proves their records agree forever even
  when all later questions adapt to the feedback.

For the [14-phase rotor](SLIP_COUNT.md), δ = 6 modulo 14 has order 7.
On the very same space δ = 1 has order 14 and needs no feedback.
The general theorem classifies exact reconstruction. The earlier
probability bound was specific to the 14-phase model.

## Physical scope

The tower has infinitely many coordinates carrying one shared drive.
The result does not recover independently driven oscillators at one bit
per move. It trades access to a growing family of phase scales for
adaptive memory. No infinite device, noise tolerance or physical origin
of time is assumed to have been demonstrated.

Run atlas/check-orbit-latency.sh and python3 -B -m unittest atlas/test_orbit_latency.py.
