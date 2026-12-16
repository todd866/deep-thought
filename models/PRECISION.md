# Which hidden loops survive two imperfect scans?

An observer measures two real outputs of a reversible system for all past and future integer ticks. The total squared amplitude is fixed at 178/3. The observer also takes two [paired scans](PAIRS.md), at ticks zero and one, using the reference readings from the [dial experiment](ScatterCube.lean). Each scan reports the sum of the squared amplitudes of the incoming and outgoing cell at every index.

**A loop can appear as we loosen the error bounds, then disappear again.** Take all dials at zero. At index 2, plot the incoming and outgoing cell means as a point in the plane. Give every pair in both scans the same absolute allowance δ on the reported squared amplitude.

| Allowance | What the observer can infer about this point |
|---|---|
| 0 ≤ δ < 15/1024 | It cannot cross the vertical axis. No full turn is possible. |
| 15/1024 ≤ δ < 1/32 | The point never vanishes. A loop of compatible states makes a full turn and cannot contract. |
| 1/32 ≤ δ | The same loop can contract to a point through compatible states. |

The states form nested sets as δ increases. Enlarging the set first admits a complete circle. Further enlargement admits a filling of that circle. The [endpoint calculation](ScatterUnwind.lean) includes both equalities.

A loop varies the proposed initial state. Only the step between the two scans advances physical time in the model. A scanner with bounded errors still returns an infinite list. A finite set of sampled indices would be another experiment.

## What determines the two thresholds?

For a candidate state, write Xᵢ = 2aᵢ² and Yᵢ = 2bᵢ² for the squared loads in its incoming and outgoing means. In the reference state these are Bᵢ = 2μᵢ² and zero. The factor two counts two instruments. The full visible history already determines the centred parts of the cells. [ScatterScans](ScatterScans.lean) checks both discrepancies from the reference.

    First scan, pair i       Xᵢ − Bᵢ + Yᵢ
    Second scan, junction    X₀ − B₀ + X₁ − B₁
    Second scan, pair i+1    Xᵢ₊₂ − Bᵢ₊₂ + Yᵢ

The outgoing load Yᵢ appears twice. Subtract the last expression from the first. Absolute allowances α and β give

    Xᵢ ≥ Bᵢ − Bᵢ₊₂ − α − β.

For n ≥ 2 define B = Bₙ, C = Bₙ₊₂, D = (B−C)/2 and T = (B+C)/2. Use equal allowances α = β = δ. For δ < D the incoming mean cannot pass through zero. For δ < B the first scan prevents the pair of means from vanishing together, so the angle can be read continuously as a point on a circle.

### Constructing the loop

Leave every mean at its reference value except in three pairs. For a unit complex number z = u + iv use the following squared loads.

| Pair | Incoming X | Outgoing Y |
|---|---:|---:|
| n−2 | Bₙ₋₂ − C | 2T − r |
| n | r u² | r v² |
| n+2 | 0 | C |

At the middle pair the actual means are √(r/2) times (u,v), retaining both signs. Elsewhere choose the nonnegative roots. The [three-pair construction](ScatterTriple.lean) preserves the total for all 0 ≤ r ≤ T. The first scan has maximum error B−r. The second stays within D, including at the junction. [ScatterTripleBudget](ScatterTripleBudget.lean) checks every index and the infinite sum.

Start at r = T. This reaches all angles at δ = D. For D ≤ δ < B, reading back the middle angle gives a continuous left inverse. If the loop shrank inside the compatible set, that inverse would shrink the unit circle within itself. For δ ≥ B we can decrease r continuously to zero. The endpoint is independent of z. [ScatterBand.sharp](ScatterBand.lean) characterises when the phase is defined everywhere and has a continuous section. [ScatterUnwind.iff_cutoff](ScatterUnwind.lean) characterises when this particular circle contracts.

## Two independent angles

Fix one δ. Among indices n ≥ 2, at most **two** can each have a globally defined phase with a continuous section. They must be adjacent. With zero dials at every index at most one qualifies. These statements follow from the geometric decay of Bᵢ and the [window bounds](ScatterBandCount.lean).

The bound two is attained. Set dials 0 through 2 to zero and the remaining dials to one. Use δ = 9/640. Pairs 2 and 3 both qualify. Their constructions [use opposite index parities](ScatterTwin.lean), and even the combined junction error fits. The two angles vary independently. [ScatterTwoAngles.attained](ScatterTwoAngles.lean) constructs a continuous map from the two-torus into the compatible set and a continuous map back whose composition is the identity.

This count concerns the specified coordinate angles. It gives no upper bound on the dimension, fundamental group or number of components of the entire compatible set.

## What happened to the infinite torus?

In the [previous experiment](ScatterResolution.lean) we kept the first scan exact and allowed any positive absolute error β on the second. Fix the first N phases at their reference values and vary every phase from N onward. For sufficiently large N this entire family fits. It cannot contract because the first scan fixes all radii.

Now also allow any positive absolute error α on the first scan. The **same family**, once sufficiently far out, can contract. Keep the first N pairs fixed. The remaining squared load in the means is at most (4/3) 4⁻ᴺ. Redistributing that load changes each reading by at most this much. Thus N ≥ 2 and (4/3) 4⁻ᴺ ≤ min(α,β) suffice, uniformly over all dial settings. [ScatterTailDisk](ScatterTailDisk.lean) deforms the tail at constant total. [ScatterTailBound](ScatterTailBound.lean) checks both scans throughout. [ScatterTailContrast](ScatterTailContrast.lean) proves the change in contractibility of the very same map into the two different sets.

This result limits what we can infer from the idealised scanner. It gives no physical dynamics for the angle choices, no mechanism that commits a record, and no measure of thermodynamic dissipation.

## Reproduce

Run the [Lean checks](README.md#checks) and `python3 -B -m unittest discover -s models -p test_scatter_window_phase.py`. The [independent tests](test_scatter_window_phase.py) compare the load equations with the forward update. The forward simulation uses 90-digit square roots and exact rational arithmetic thereafter.
