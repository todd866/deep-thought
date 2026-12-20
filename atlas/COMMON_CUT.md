# Vary the pulse time and keep the later readings fixed

A moving clock can reproduce [one sequence of square pulses](SCALAR_RETURN.md). To test whether responses track elapsed delay, vary the perturbation step j across trials and read at the same absolute steps in every trial. For instance, perturb at one of steps 0 through 4 and read at steps 9 through 13. A response at positive square delays gives the five columns of the identity. An absolute clock that gates a stored amplitude at square steps gives the same column every time.

## The assumption that carries the argument

Take a common intermediate instant after all candidate perturbations and before all readings. Let xⱼ(s) be the full state there for amplitude s in trial j. Require xⱼ(0) = a for every trial. The state can include a running clock, arbitrary internal memory and environmental degrees of freedom. The baseline can move between instants and experiments of different sizes. Future reading i must depend on the trial only through this state, via a common function rᵢ.

Assume differentiability at the indicated baselines. The response Mᵢⱼ is the derivative of rᵢ(xⱼ(s)) at zero. By the chain rule it equals Drᵢ(a) applied to xⱼ′(0). Hence the columns all lie in one linear image of the intermediate state space. This reasoning allows a different future map for every reading.

## Two bounds for n trials and n readings

* If every entry differs from the identity by at most ε with nε < 1, the state has at least n dimensions.
* If every entry differs by at most 1/4, a d-dimensional state requires n ≤ 6ᵈ. In particular, 37 distinguishable responses exclude two dimensions, even at this fixed tolerance.

For the second bound, multiply each column by four. In the maximum norm their lengths are at most five and their pairwise distances at least two. The open unit balls centred there are disjoint inside the radius-six ball in the image subspace. Comparing volumes gives the bound. The constant six is sufficient. No optimality is claimed.

For k ≥ 2 choose n = 2k−1 and read at steps k²+i with i and j from 0 through n−1. Only i=j gives a square delay. No fixed finite dimension fits all such experiments, even if the state and readout maps are chosen anew at every size. The tolerance bounds errors in derivatives in units of the target pulse height. It does not directly bound errors in individual raw measurements. Every finite experiment yields only a lower bound.

## Why matching zero readings is insufficient

Store (j,s) as two real numbers. Read s times the Lagrange interpolation polynomial that is one at tag i and zero at the other trial tags. Every unperturbed reading vanishes and the response matrix is exactly the identity at every finite size. The intermediate states (j,0) differ before any signal is applied. This is why resetting a timer or delivering a trial identifier can defeat the inference.

The [Lean file](CommonCut.lean) checks the chain rule, both dimension bounds, the unbounded family and the differentiable tag counterexample. [Exact examples](test_common_cut.py) compare the schedules and the separation margin. Run sh atlas/check-common-cut.sh and python3 -B -m unittest atlas.test_common_cut.
