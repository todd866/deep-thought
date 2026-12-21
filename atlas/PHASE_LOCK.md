# Optimal speed forces collective motion

The [pooling theorem](PHASE_POOL.md) gives an optimal construction using
one shared waveform. Must independent controls ever produce such a waveform?

Take any finite collection of hidden real coordinates with speed limits
kᵢ. Write K² = ∑ kᵢ² and let L bound visible complex speed. Assume the
visible output depends continuously on time and the requested unit phase,
starts at 1 and ends at that phase. Visible and hidden squared amplitudes
sum to 1. Work at the exact capacity limit 4/L² + 4/K² = 1.

**For at least one request, every active coordinate must move at its
own maximum speed along a single shared ramp at each end of the run.**
With δ = 2/K², the same request satisfies

* From time 0 to δ, Hᵢ(t) = mᵢ t with |mᵢ| = kᵢ.
* At time 1/2 the visible signal vanishes.
* From time 1−δ to 1, Hᵢ(t) = nᵢ (1−t) with |nᵢ| = kᵢ.

The sign choices may differ between intervals. For eight unit-speed
coordinates, the boundary visible cap is √8. The first and last quarters
are forced ramps. The earlier example with visible cap 3 has slack,
so this rigidity theorem does not apply to it.

## Why it happens

Winding forces a visible zero. Apply the speed bounds from the closer
endpoint and from that zero. Conservation forces the zero to be at
the midpoint and forces both bounds to be tight at a common checkpoint.
Equality in a finite sum of squared coordinate bounds makes each one
tight. Each coordinate must cover its entire allowed distance, leaving
no time to pause or reverse. Apply the same argument from the other end.

This is a necessary pattern under exact optimality. It imposes no
interaction law and establishes neither spontaneous phase locking nor
how a physical system could learn the optimal control.

Run `atlas/check-phase-lock.sh` for [PhaseLock.lean](PhaseLock.lean).
The theorem `forced` uses a = 2/L and b = 2/K.
