# One early snapshot with multiple harmonics

For the normalized oscillator flow a″ = −C sin a, C = 1 + mean cos a,
assume common zero angles, initial speeds bounded by B > 0, and a known
time 0 < t ≤ min(1/2,1/B). Observe the K numbers mean cos(l a(t)),
l = 1,…,K, each with deterministic absolute error ≤ ε ∈ [0,1].
The target is the initial absolute speed law in W₂. No energy constraint
or bound on population size is imposed. Signs can be reflected independently.

**Claim (paper proof).** At fixed B,t the worst-case optimal error is of
order 1/K + √ε. In particular a single snapshot with K readings of
precision 1/K² suffices for error O(1/K). The [single gain obstruction](PRECISION_FLOOR.md)
concerns a different instrument. This one must resolve angular harmonics
through frequency K, and assumes their errors stay controlled.

## The short-time map

Use any coupling of two weighted finite launch laws. Denote RMS speed
gap by V, angular gap by D(s) and H = sup D(s)/s over 0 < s ≤ t.
H is finite by bounded acceleration. The gain gap is at most D(s) by
cosine Lipschitz continuity and Cauchy–Schwarz. The RMS acceleration
gap is at most 3D(s). Twice integrate in the coupled Euclidean norm.
The RMS discrepancy between the angular difference and s times the
initial velocity difference is at most

    3 H ∫₀ˢ (s−r)r dr = H s³/2.

Thus H ≤ V + H t²/2 and the correction F(X) = a_X(t)/t − X is
1/7-Lipschitz in coupled RMS. Here X denotes the entire vector of speeds,
including its fixed weights. Using the zero launch as reference bounds
the RMS correction by B/7. The same absolute bound holds per member
by the identical argument with the maximum norm. For each individual
compare to the zero trajectory with its own prescribed C held fixed.
The same estimate with initial speed X_i gives |F_i| ≤ X_i/7.
Consequently the angles are in [0,8/7], inside the folded circle.

Given a target angular histogram Y, start X₀ = 0 with its weights.
Iterate X_{j+1} = clip(Y/t − F(X_j), 0, B) coordinatewise. Couple Y
optimally to the true angular law and lift the coupling to true launch
labels, splitting weights if necessary. Splitting identical trajectories
does not change their gains. Clipping is nonexpansive, so if the angular
W₂ error is d then the speed error after j steps is at most

    B 7^(−j) + (7/6) d/t.

## A histogram from noisy cosine readings

Set n = K+1, N = 2n, θ = π/(K+2), and w_j = √(2/(K+2)) sin((j+1)θ)
for 0 ≤ j ≤ K. The squared weights sum to one by the geometric sum.
For each angle x, randomly reflect its sign with equal probability.
On the full circle grid z_r = 2πr/N, give r conditional probability

    |Σ_j w_j exp(ij(z_r−x))|²/N

using the reflected x. Discrete orthogonality gives total mass one and
expected cosine of the displacement ρ₁ = Σ_j w_j w_{j+1} = cos θ,
with zero extension. The last equality follows by the sine recurrence.
After folding to [0,π], distance is at most circular arc distance,
which is at most π/2 times chord length. Thus the ideal grid RMS error
is at most (π/2)√(2−2 cos θ) ≤ π²/(2(K+2)).

Write ρ_l = Σ_j w_j w_{j+l}, so |ρ_l| ≤ 1. Expanding the square,
averaging signs and summing grid indices −j through j gives the folded
CDF at jπ/n, for j = 0,…,n−1, from the readings b_l:

    (2j+1)/N + Σ_{l=1}^K ρ_l b_l sin((j+1/2)πl/n)/(n sin(πl/(2n))).

For noisy readings each sine coefficient changes by at most ε/l.
These sine vectors are orthogonal with mean square 1/2 by product to
sum and finite geometric sums. The mean squared CDF error is at most
ε² Σ 1/(2l²) ≤ ε² by integral comparison. Clip to [0,1] and sort.
Neither operation increases squared distance to the true ordered CDF
(uncross any inversion). Append the final 1 and difference to obtain masses.
Quantile coupling crosses each grid edge with probability equal to its
absolute CDF gap, giving expected distance ≤ πε by Cauchy–Schwarz.
Squared distance is at most π times distance. Therefore

    d ≤ π²/(2(K+2)) + π√ε.

## Two lower bounds

For the harmonic count, set m = K+1. Use the two rotated m-gons from
[Precision floor](PRECISION_FLOOR.md), mapping their cosine coordinates
affinely onto [cos(3Bt/4), cos(Bt/4)] and applying arccos. This gives
two angular lists Y with matching first K cosine harmonics since cos(lx)
is a degree-l polynomial in cos x by the cosine recurrence. Sorted gaps
telescope to Bt/2 as before. Angular W₂ is at least Bt/(2m).
Both lists are attainable. The iteration above contracts on the closed
speed cube for each list and its fixed point never clips because
Y/t lies in [B/4,3B/4] and |F_i| ≤ B/7. The forward map has W₂ Lipschitz
constant 8t/7 by propagating an optimal initial coupling. Hence the speed
laws differ by at least 7B/(16m), forcing error ≥ 7B/(32m).

For ε > 0 choose rational p in [ε/2,ε]. Compare all rest to a population
with fraction p at launch speed B and everyone else at rest. Stationary
members stay fixed, so every harmonic differs by at most 2p. The midpoint
record is compatible with both, forcing error ≥ B√(ε/2)/2. Both pairs
can use identical reported sizes within each pair.

## Verification boundary

[Lean](HarmonicInverse.lean) checks the scalar force inequality, contraction
arithmetic, iteration bound, sine recurrence and correlation identity.
The coupled integration, CDF construction and minimax proof are analytic.
The [illustration](harmonic_inverse.py) uses floating point and a finite
Verlet solver. Its discretisation error is outside the exact-flow theorem.
In the [test](test_harmonic_inverse.py) at B = 4, t = 1/4 with alternating
errors ±1/K² and seven members, the measured W₂ errors were 0.247, 0.162,
0.090 and 0.047 for K = 32, 64, 128 and 256. This varies both precision
and harmonic count. It does not isolate the effect of either one.
