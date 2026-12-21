# A shared ramp survives extra speed capacity

Consider the [eight-coordinate model](PHASE_POOL.md) with visible speed
limit 3 and hidden speed limits 1. The optimal visible limit is √8.
Even with that extra capacity, every admissible family has a request
for which one fixed sign per hidden coordinate predicts its trajectory
throughout the first or last quarter.

At distance s from the chosen endpoint, predict ±s. At every instant
in that quarter the mean absolute error across all eight coordinates
is at most 1/32. At the inner edge the predicted magnitude is 1/4,
so the mean observed magnitude is at least 7/32, or 87.5% of the maximum.
The estimate permits outliers. It does not bound instantaneous velocities
or give an advance procedure for selecting the request or signs.

## General bound

Keep the assumptions of [the exact result](PHASE_LOCK.md) but allow
slack. Write a = 2/L and b = 2/‖k‖ for the visible and pooled hidden
limits. Put d = b²/2. For one request and the endpoint closer to the
visible zero, choose slopes mᵢ of magnitude kᵢ. Throughout 0 ≤ s ≤ d
the errors eᵢ = Hᵢ − mᵢs satisfy

    ∑ eᵢ² ≤ ∑ kᵢ d |eᵢ| ≤ (1 − b²)(1 − a² − b²)/a².

To see why, look at distance d from that endpoint. The visible
amplitude cannot exceed (1−b²)/a because it must reach zero by a
distance of 1/2. Conservation therefore bounds the deficit in hidden
squared amplitude. Choose signs from the hidden values at d.
A component that deviated from its signed ramp earlier cannot recover
the lost distance without exceeding its cap. Summing these deficits
gives one bound valid simultaneously throughout the interval.

At exact capacity the bound vanishes. The [stronger endpoint result](PHASE_LOCK.md)
then guarantees both intervals. Here the target rotations and conservation
remain exact. Only the speed budget has changed.

Run `atlas/check-phase-near-lock.sh` for [PhaseNearLock.lean](PhaseNearLock.lean).
