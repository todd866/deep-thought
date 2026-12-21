# How much motion must a temporary change of record carry?

Use the [alternating target](PHASE_TRAVEL.md) obtained by adding +1/3,
−1/3, +1/3, … turns to the starting phases. Every local comparison
xᵢ − 2xᵢ₊₁ returns to its starting value. Allow any continuous path
between the configurations, including motion away from the initial record.

Lift each phase from its initial value to the real line and call its net
displacement Tᵢ. Every link winds by the integer Wᵢ = Tᵢ − 2Tᵢ₊₁.
A nonzero winding forces the recorded comparison through a half turn.
A comparison that goes out and back can also cross this point with zero
net winding. The results below count absolute net winding per link.

## A sharp lower bound without a speed assumption

For every path and every prefix of n links, Lean verifies

    2 Σ |Wᵢ| ≥ n + 3(|Tₙ| − |T₀|),   0 ≤ i < n.

For a single fixed path, every average strictly below 1/2 is eventually
exceeded. An explicit path achieves exactly one turn per two links,
alternating zero and one in absolute winding. Thus 1/2 is the optimal
asymptotic rate. The finite boundary term matters if a different path
can be chosen for each prefix with unbounded initial rotation.

Each phase must move at least 1/3 turn in absolute net displacement.
If Wᵢ vanishes, the displacement halves from one phase to the next.
Otherwise |Wᵢ| ≥ 1. Together with the triangle inequality these cases give
2|Wᵢ| ≥ 1 + 3(|Tᵢ₊₁| − |Tᵢ|). Summation cancels the interior terms.

## How far apart can slips be?

If |Tᵢ| < 2^L / 3, at least one of the next L links starting at i
winds and crosses half a turn. Otherwise L exact halvings would put
the final displacement below 1/3. With a uniform budget in
[2^(L−1)/3, 2^L/3), one slipping link per L is attainable.

| Block length L | Maximum phase displacement used | Absolute turns on the one active link | Mean per link |
|---:|---:|---:|---:|
| 1 | 1/3 | 1 | 1 |
| 2 | 2/3 | 1 | 1/2 |
| 3 | 4/3 | 3 | 1 |
| 4 | 8/3 | 5 | 5/4 |
| 8 | 128/3 | 85 | 85/8 |

Within each block, choose the last phase's shortest signed displacement
and double it backwards to the start. Interpolate all lifts linearly.
Only the last link winds. Substitution gives (2^L − (−1)^L)/3 absolute
turns there. The table describes this particular construction. The proof
of the minimum mean compares against all continuous paths.

This is a spatial count over the links of an infinite chain. The path
parameter carries no prescribed speed, energy or thermodynamic cost.
A changed comparison can leave no persistent trace in the final readings.
The related [phase slips](PHASE_SLIPS.md) and [speed](SLIP_SPEED.md)
results treat a different multiplier and the timing of excursions.

Run atlas/check-slip-spacing.sh for the Lean audit. The independent
atlas/test_slip_spacing.py checks 32 block lengths and uses dynamic
programming over bounded phase lifts through 48 links and 16 budgets.
