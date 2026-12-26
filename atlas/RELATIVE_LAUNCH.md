# Reading the wait without an external stopwatch

In the [launch model](LAUNCH_DELAY.md), the smallest reversible sender
can take any of four initial phases to the same launch state. It does
so at four different delays. Can an observer at launch recover the
initial phase without having watched the start?

Add two passive internal references. They do not affect the launch.
Their initial phases are r and r+e modulo four. Each step adds one to
the first and two to the second. After d steps their readings are

    X = r + d
    Y = r + e + 2d
    Y − X = e + d      (mod 4).

For a known initial offset e, the difference recovers d modulo four.
If the wait is at most three, this gives the exact delay. Running the
joint sender and clock backwards from the launch state by d steps
identifies the initial state. No absolute value of r is needed.
Four additional steps leave the pair unchanged. These references
cannot distinguish arbitrarily long waits.

## Exact reliability with imperfect preparation

Assume the delay d is uniform on four values, the common starting phase
r is independently uniform, and the relative error e is independent of
both. The first condition holds for the minimal sender with four equally
likely origins and deadline three. The observer knows the distribution
of e but sees only the two readings at launch.

| Distribution of initial offset | Either reading alone | Both readings |
|---|---:|---:|
| Fixed and known | 25% | 100% |
| Relative weights 5, 2, 1, 0 | 25% | 62.5% |
| Uniform | 25% | 25% |

For fixed e the map from (d,r) to (X,Y) is a bijection. Thus every pair
of readings has probability 1/16 for every offset distribution. Even a
complete histogram of unlabelled launch pairs cannot distinguish the
three rows. With a proposed delay d, the observed pair requires exactly
one error e = Y−X−d and one common phase r = X−d. The posterior weights
are consequently a rearrangement of the error weights. The best decoder
subtracts a most probable offset. Its success probability is exactly the
largest offset probability. Either reference alone is uniformly masked
by r for each delay.

This also works for finite additive abelian groups when the two shifts
are d and 2d. The four-phase example has reference periods four and two.
Giving both references equal speeds would hold their difference fixed.

## What was paid for

The extra references enlarge the physical system. A fixed offset
restricts their initial pair to four of sixteen configurations.
Under the stated uniform assumptions the available timing information
is 2 − H(e) bits, precisely the initial mutual information of the two
references. Here H is Shannon entropy in bits. At launch the references
are independent of one another after averaging over delays, although
their joint values can identify the delay. The accounting follows
directly from the posterior and uniform marginals.

This is a transfer of correlations in a discrete reversible model.
The common step, the initial alignment and access to both readings are
assumed. The result establishes neither spontaneous synchronisation nor
a heat cost for preparing the alignment. If the observer has no evidence
about preparation, the observed pair alone cannot certify reliability.

[Lean](RelativeLaunch.lean) checks the translation dynamics, recovery,
four-step ambiguity, single-reference and joint scores, and the uniform
pair law. The entropy identity follows on paper from these distributions.
[Tests](test_relative_launch.py) enumerate offset weights on four and five phases,
check the entropy identity and run the four-phase decoder against the
minimum sender. Run atlas/check-relative-launch.sh and
python3 -B atlas/test_relative_launch.py.
