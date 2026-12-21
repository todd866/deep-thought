# Half a wave update, but no third

[OddSpectrum](ODD_SPECTRUM.md) identifies each square-bounded frame on
the prepared orbit with an update index modulo its odd period P. Enlarge
the orbit to all consistent choices of those indices, one at each depth.
The theorem frameCode checks the identification on the actual wave.
The theorem approx shows that every finite part of every enlarged state
occurs at some ordinary update. This is the inverse limit of the cycles.

A rule is continuous here when, at each input, every requested output
prefix is settled by some finite input prefix. A d-th root is a single
such rule that, repeated d times, advances the system by one update.

[Lean](OddRoots.lean) proves that this rule exists exactly for d = 2ᵇ,
and is then unique. At each level the half-step adds the inverse of two.

| Prefix period | Half-step shift | Two shifts modulo the period |
|---:|---:|---:|
| 3 | 2 | 1 |
| 15 | 8 | 1 |
| 105 | 53 | 1 |
| 315 | 158 | 1 |

The half-step is locally indistinguishable from waiting a suitable integer
number of ordinary updates. No single nonnegative integer works at all
depths. The theorem outside proves this at the initial state for every
nontrivial root.

## Why changing the rule cannot produce thirds

Any root commutes with the update. Its action on the initial state
therefore fixes its action on every ordinary update. Finite-prefix
approximation and continuity force it to add the same coherent offset
everywhere. Thus d times that offset must equal one at every level.
Every odd prime eventually divides a period, excluding any d with an odd
prime factor. Powers of two are invertible at every level and their
inverses agree on shared prefixes.

This also excludes a real-time flow of continuous maps on this enlarged
space with the given unit update, since the map at time 1/3 would be a
third root. Lean checks this as noRealFlow. The construction gives no
physical duration to a half-step and assumes the square-barrier wave.

Run atlas/check-odd-roots.sh against the highdimensional checkout at the
pinned source revision df1ba57b8.

[Preparation sensitivity and prior art](WAVE_AUDIT.md)
