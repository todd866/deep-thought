# The price of putting more bits into fewer dimensions

Suppose every n-bit pattern can be prepared. At an intermediate instant, one state x(w) represents each word w. Each later question i has a fixed real readout rᵢ of that state. All trial-dependent memory that affects answers must be included in the state. A clock or a stored trial tag can be part of it.

The [earlier derivative bound](COMMON_CUT.md) assumes a shared unperturbed state. Here the preparations can differ arbitrarily within a ball of radius R in a real normed space of dimension d. We count distinct recoverable patterns, regardless of how the state evolved.

## Finite outputs

Let the desired answers be ±1 and require absolute error ε < 1 on every answer for every word. Suppose each readout changes by at most L times the distance between any two prepared states. Then

    2ⁿ ≤ (1 + RL/(1−ε))ᵈ.

Two distinct words disagree somewhere, so a readout must separate them by at least 2(1−ε). Rescale all states by L/(1−ε). Open unit balls around them are disjoint and lie in a ball of radius 1 + RL/(1−ε). Comparing volumes gives the bound.

For R = 1 and n = bd with positive integers b and d, the smallest possible gain across such spaces is (1−ε)(2ᵇ−1). The cube with maximum norm attains it. Place 2ᵇ levels along each axis and assign words bijectively to the grid. Give each readout its target sign times 1−ε. The minimum grid spacing is 2/(2ᵇ−1), so these readings satisfy the gain bound and admit globally Lipschitz real extensions.

## Tolerance to state disturbances

Instead suppose any decoder must recover w exactly from every state strictly within distance ρ of x(w). It can be discontinuous. With R = 1 the same disjoint-ball argument gives 2ⁿ ≤ (1 + 1/ρ)ᵈ. In particular ρ(2ᵇ−1) ≤ 1. The same grid attains this open radius. At the exact midpoint of adjacent levels either word could have been prepared.

| Bits per dimension | Minimum gain for exact ±1 outputs | Maximum open radius |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 3 | 1/3 |
| 4 | 15 | 1/15 |
| 8 | 255 | 1/255 |

These are separate guarantees for two readout tasks. For example, storing eight bits on one axis gives a maximum open radius of 1/255. Splitting the same eight bits across four axes gives 1/3 in the maximum norm, an 85-fold increase. This comparison fixes the state radius and norm convention. It does not fix energy, preparation cost or hardware.

The general bounds hold for any finite-dimensional real normed space. The sharp construction uses the maximum norm. The result gives no dimension estimate from finite readings alone without independent control of state range and either readout gain or disturbance tolerance. A collection of n individual pulses supplies only n cases unless all 2ⁿ combinations can also be distinguished.

[Lean](FiniteReturn.lean) proves both bounds, a grid construction and the extension of the scalar readouts. [Exact checks](test_finite_return.py) verify small grids, slopes and the midpoint ambiguity. Run sh atlas/check-finite-return.sh and python3 -B -m unittest atlas.test_finite_return.
