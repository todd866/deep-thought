# What adaptive and joint measurements can recover

Take equal prior odds of two phase ensembles with densities 1+f and 1−f
relative to normalised Haar measure on the n-torus. Assume |f| ≤ 1 and
every proper marginal uniform. For a reported sign g, the success
probability is (1 + E[f g])/2. Call E[f g] the contrast. This experiment
compares records at a single observation, with no assumption about a
time series. The threshold 0.602879 below is a common numerical benchmark
from the [parity ledger](PARITY_LEDGER.md), not a new reset theorem.

## One balanced bit per coordinate

Even for a fixed f, the best adaptive decision tree equals the best
nonadaptive product of balanced local signs in supremum contrast.
At each step a tree may choose the next unused coordinate and any
balanced measurable partition from the transcript. It may stop early.

Fix a complete path. Its leaf is a rectangle. Choose the local signs sᵢ
positive on the chosen halves. Then

    E[f | leaf] = E[f ∏ᵢ(1+sᵢ)] = E[f ∏ᵢ sᵢ].

Every term missing a coordinate vanishes by the marginal assumption.
An incomplete path has zero bias. Thus every leaf's absolute bias is at
most the best product contrast. Averaging with Haar leaf probabilities
proves the upper bound for arbitrary output logic, and a fixed product
is itself a legal tree. Independent randomisation cannot improve this.
Both [balanced-reader bounds](READER_MATCHING.md) therefore survive
adaptive order and adaptive selection of partitions.

## Joint access changes the dimension scaling

A joint decision can attain E|f| by reporting the sign of f. For smooth f
every nonzero Fourier coefficient has all n indices nonzero by the marginal
assumption. Hence

    E ||∇f||² ≥ n E f² ≥ n (E|f|)².

The first inequality follows by weighting squared coefficients by their
squared frequency lengths. This linear order is attainable. Put
u = Σ θᵢ modulo 2π and take

    f = 0.9 (9 cos u − cos 3u)/8 = 0.9 (3 cos u − cos³ u)/2.

The cubic is monotone on [−1,1] and odd. Both densities are smooth,
strictly positive and uniform on every proper projection. The derivative
in u has magnitude at most 1.35, so the peak gradient is at most 1.35√n.
The joint sign of cos u attains contrast 0.9 × 7/(3π) ≈ 0.668451 by
integrating |cos| and |cos|³. In contrast, the [single phase sum
bound](PHASE_PARITY.md) limits every balanced adaptive tree above to
0.58 (2/π)^(n−3) for n ≥ 3. The required mean squared gradient for fixed
contrast drops from quadratic to linear when joint sensing is allowed.

## How many local bits simulate the joint advantage?

Now allow revisiting coordinates, arbitrary unbalanced binary queries and
adaptive choice of coordinate and test based on earlier answers. The
controller sees only answers. There is no other timing or analogue channel.
For the displayed f the worst-case depth for contrast 0.602879 is

    (n/2) log₂ n + O(n).

**Lower bound.** Each positive-volume leaf is still a rectangle with
coordinate masses pᵢ and volume v = ∏ pᵢ. For any nonzero integer harmonic
the absolute conditional mean on a set of mass p is at most
sin(πp)/(πp). Rotate to the real axis and fill the highest cosine values
first, whose preimage has the same mass for every harmonic. This average
is at most exp(−π²p²/6). To see this, write x = πp. The derivative of
(1−x²/3) sin x − x cos x is x(sin x − x cos x)/3 ≥ 0 on [0,π].
Thus the derivative of log(sin x/x) is at most −x/3. Integrate from
zero and take limits at the endpoints. Factorising both harmonics
across the rectangle and applying AM–GM gives

    |E[f | leaf]| ≤ 1.125 exp(−(π²/6) n v^(2/n)).

Leaves below volume n^(−n/2) have total mass at most 2^b n^(−n/2)
at depth b. All others have bias at most 1.125 exp(−π²/6). Thus if
b ≤ (n/2) log₂ n − log₂ 3, the total contrast is at most
0.9/3 + 1.125 exp(−π²/6) < 0.518. Independent randomisation cannot
improve this bound since it holds conditional on the seed.

**Upper bound.** Use M equal bins per angle, rounding 8√n up to a power
of two. Offset one grid by half a bin relative to the others so the sum
of centres is uniform on (2j+1)π/M modulo 2π under Haar. Report its
cosine sign. Put x = π/M and sinc(t) = sin(t)/t. Averaging harmonic k
over the independent within-bin errors multiplies it by sinc(kx)^n.
On the centre grid, the average of cosine sign times cos(ku) equals
2 sin(kπ/2)/(M sin(kx)) for k = 1,3. This follows by summing the
geometric progression over the positive semicircle and doubling.
The resulting contrast is exactly

    (1.8/π) [(9/8) sinc(x)^(n−1) + (1/24) sinc(3x)^(n−1)].

Using sinc(t) ≥ 1−t²/6 and Bernoulli's inequality gives a lower bound
of (1.8/π)[(9/8)(1−π²/384)+(1/24)(1−9π²/384)] > 0.646.
This uses at most n(4 + (log₂ n)/2) bits. At n = 64 the lower bound
excludes depth 190, and 384 bits attain contrast about 0.64748.
These bounds concern the specified example and worst-case binary
communication. They do not establish a physical cost for a joint sensor.

[Lean](PhaseParity.lean) checks finite path expansion under vanishing
moments, weighted averaging and the gate identity. The continuous
analysis and communication estimates are analytic. [Tests](test_joint_reader.py)
check an adaptive tree, small interval unions, quadrature and the depth bounds.

[Early stopping and transcript entropy](VARIABLE_READER.md) give the leading average cost for arbitrary fixed phase-sum signals.
