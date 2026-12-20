# A collective reading can converge while almost every site disagrees

Set an infinite line of real-valued sites initially to −1 and hold a
source at +1. Each site moves towards its upstream neighbour at a rate
equal to their difference. No switching schedule is needed.

    u₀′ = b − u₀
    uₙ₊₁′ = uₙ − uₙ₊₁
    R(t) = ∑ 25⁻ⁿ uₙ(t)

[Lean](MomentCascade.lean) proves three simultaneous facts in
`apparentAgreement`. For any positive tolerance, at all sufficiently
late finite times, the following hold.

* R is within tolerance of 25/24, the reading for unanimous +1.
* All but finitely many sites are still negative.
* The full instantaneous state determines the complete initial state
  exactly by evolving backwards for the same duration with the same source.

## The order of limits

For fixed n the value tends to +1 as time grows. For fixed finite t the
value tends to −1 as n grows. The two iterated limits are opposite.
A summable sensor weight gives remote sites very little influence, so
agreement in that sensor can coexist with disagreement at a fraction of
sites tending to one along longer and longer prefixes.

For arbitrary initial values a and constant source b the solution is

    uₙ(t) = b + exp(−t) ∑_{i=0}ⁿ (tⁱ/i!) (aₙ₋ᵢ − b).

The finite sum gives the differential equation and pointwise limit.
Uniqueness follows site by site using an exponential integrating factor.
It gives the group law and exact inverse. For bounded inputs and source
in [−1,1], dominated convergence gives the collective limit (25/24)b.
For constant initial data, the infinite exponential series gives the
far-end limit at each finite time.

## Physical scope

This is an autonomous relaxation model with a fixed boundary signal.
It models scalar responses, without the scheduled controls in the
[phase drive](MOMENT_PULSE.md). It assumes continuous time and a
preferred direction. It does not derive oscillator synchronisation or
spontaneous selection of the source. Mathematical invertibility requires
exact state access. At site zero, reconstruction amplifies absolute errors
by exp(t). Neither thermodynamic reversibility nor recovery from R alone
follows.

Run `sh atlas/check-moment-cascade.sh` from the repository root.
