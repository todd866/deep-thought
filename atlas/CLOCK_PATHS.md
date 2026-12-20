# Continuous paths are exactly changes of clock

Consider all sequences of unit phases satisfying qⱼ = qⱼ₊₁⁴. Use the product
topology, so continuity means that each individual phase moves continuously.
There is no speed constraint. [ClockPaths.lean](ClockPaths.lean) shows that
the relations alone force every continuous deformation to have the form

    qⱼ(u) = qⱼ(0) exp(iπ s(u) / 4ʲ)

for one continuous real function s with s(0) = 0. It can pause, reverse or
change speed. The path parameter u is supplied in this theorem. It does
not establish an origin of physical time.

## Why one clock suffices

Divide each moving phase by its starting value. Lift each relative circle
path to a real angle starting at zero. At adjacent modes, one lifted angle
and four times the next project to the same circle path. Uniqueness of
the lift forces equality, fixing every angle from the first. This is
`lift`. Conversely a linear change in clock offset gives a path (`paths`).

For example, rotating every phase together from zero to a third of a turn
has compatible endpoints. Halfway through, the fourth-power relation fails.
The theorem rules out every other continuous route between those endpoints
that preserves the relation, by the earlier [third-turn result](CLOCK_ORBIT.md).

## What the topology permits

* `approach` and `denseMotion` show that from **any** starting state one
  can align any finite prefix of any target by a time shift. The required
  shifts need not converge.
* `connected` proves the whole space is connected as the closure of a
  continuous real orbit. `separate` puts each [repeated binary message](CLOCK_WORDS.md)
  in a different path component. Thus uncountably many path components
  are each dense in the whole connected space. This is the familiar
  solenoid topology realised in the oscillator model.
* `invariant` and `nowhere` concern functions unchanged by **every** clock
  shift, with values in a Hausdorff space such as real numbers or discrete
  labels. Continuity at even one state forces the function to be constant.
  To see this, approximate that state by shifts of any other state. The
  function stays fixed on the approximating sequence.

An exact, nonconstant label for these histories must therefore be
discontinuous everywhere. A sensor with an external clock or a measurement
that varies along an orbit need not obey this restriction. The result is
specific to this phase constraint and topology.

Run `sh atlas/check-clock-paths.sh` and `sh atlas/check-tests.sh -p test_clock_paths.py`.
The rational controls illustrate prefix alignment, reversing a clock, breaking
a constraint during interpolation and a return visible only at finite depth.
