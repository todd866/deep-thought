# Can phase slips stay sparse at bounded speed?

In this model a continuous path connects two phase banks in different
clock orbits. During the transition the links may break. Write mⱼ(t) for
the phase ratio qⱼ(t)/qⱼ₊₁(t)⁴. Alignment gives 1 and opposition gives −1.
Time here is a supplied path parameter in [0,1].

The [previous result](PHASE_SLIPS.md) forces infinitely many links to reach
opposition. [SlipSpeed.lean](SlipSpeed.lean) asks how their timing matters.

## A common pace forces simultaneous disruption

Suppose the mismatch curves are equicontinuous. For any tolerance, a single
time increment limits the change in every link to that tolerance. A common
finite speed bound suffices. Individual continuity alone is weaker.

The theorem `crowd` gives one accumulation time. For every positive tolerance
there is an interval around it on which **the same infinite set of links**
stays within that tolerance of opposition. The set can depend on the tolerance.
The proof selects slips at increasing depths and takes a convergent subsequence
of their times. The common pace extends each late slip across a shared window.

Consequently, on some interval the sum of |mⱼ(t) − 1|² over all j diverges
at every instant (`divergent`). If at each instant only finitely many links
deviate by more than one, then a common pace makes a change of orbit
impossible (`sparseBarrier`). For example, rotating every phase by t/3 turns
at once gives mⱼ(t) = exp(−2πit) for all j. The divergence here counts
infinitely many simultaneous departures, each individually bounded.

## What an amplitude-weighted observer sees

On the serial path constructed earlier, at most one link is disturbed at
a time. It violates the common pace assumption (`serialCost`). Nevertheless
`totalRate` proves, for any chosen depth cutoff and endpoints,

    ∑ⱼ 2⁻ʲ |mⱼ(t) − mⱼ(u)| ≤ 320 |t − u|.

This is a uniform Lipschitz bound on the entire weighted mismatch vector.
The geometric weights offset the shortening correction intervals. Only two
indices can contribute to any comparison of two instants. The constant is
an upper bound. The test case of a third-turn change has raw midpoint
difference quotients of 16·2ʲ and weighted quotients of 16.

These conclusions concern different paths and different measures. The
serial path has a finite unweighted mismatch sum at each instant. Neither
measure is identified with physical energy, and the bound does not cover
the speed of the underlying individual phases or prove fluid regularity.

Run `sh atlas/check-slip-speed.sh` and `sh atlas/check-tests.sh -p test_slip_speed.py`.
