# A topology change at determinant magnitude one quarter

Let P be a real N by N row-stochastic matrix, N ≥ 3. In the space of
such matrices the following statements hold.

* The open set |det P| > 1/4 strongly deformation retracts onto the
  permutation matrices. There are N! components, each contractible.
* For 0 < t ≤ 1/4 the closed set |det P| ≥ t has just two path
  components, distinguished by determinant sign.

This statement concerns stochastic matrices. Its application to
[phase memory](PHASE_VOLUME.md) uses a separate rotation argument.

## Two diffuse rows

If two rows have every entry ≤ 1/2 then |det P| ≤ 1/4. Expand every
other row as a convex combination of coordinate vectors. Each resulting
determinant is zero or a signed two-by-two minor of the two specified
rows. Both products in that minor lie in [0,1/4].

## A unique replacement

Fix a sign σ in {−1,1} and suppose σ det P > 1/4. Fix a row. Replacing
it by a coordinate vector eᵢ keeps the signed determinant above 1/4 for
at least one i, by linearity and averaging. Suppose it works for i and j
with i ≠ j. Replace the row by their midpoint. This still works, so
every other row p has a unique majority column k with pₖ > 1/2.

Expand each such p using the convex decomposition

    (2pₖ−1)eₖ + Σ_{ℓ≠k} 2pℓ (eₖ+eℓ)/2.

With the distinguished midpoint fixed, every term containing another
midpoint is bounded by 1/4 by the two-row argument. Thus the term
using all the other majority vectors must itself exceed 1/4 in signed
determinant. Those vectors occupy distinct columns, missing precisely
one of i,j, say i. Filling i gives a permutation with sign σ.

Relabel i and j if needed so i is the missing column. Now fill j instead and use the same expansion for the other rows.
The all-majority term vanishes. With one midpoint the only possible
nonzero contribution moves the occupant of j to i, a transposition
from the previous permutation. The midpoint term then has signed
determinant −1/2.
With two or more midpoints the two-row bound applies again. Thus
filling j cannot work. This contradiction proves uniqueness.

## Components and the sharp boundary

The unique replacement index is locally constant since its defining
inequality is strict. Interpolate the chosen row linearly to its
replacement. The whole segment stays in the same open set by row
linearity. Repeat in fixed row order, choosing each replacement for the
current matrix. This is a continuous homotopy, fixes every permutation
throughout, and ends at a permutation because the final matrix is
nonsingular. It therefore gives the stated strong deformation retraction.
The same proof works with a strict cutoff between 1/4 and 1.

At any positive closed cutoff, choosing some nondecreasing replacement
in each row still gives a path to a permutation. For a three-cycle C
on three coordinates, leaving all others fixed,

    det((1−s)I+sC) = (1−s)^3+s^3 = 1/4+3(s−1/2)^2.

Multiplying this path by permutations connects those differing by a
three-cycle. Three-cycles generate the alternating group, and a sign
change would require zero determinant. This proves the second claim.

[Lean](QuarterGate.lean) checks the minor, averaging and majority
expansion arithmetic, uniqueness given the expansion bounds, and
segment preservation. The alternative proof below verifies the matrix-level
choice directly. The strict homotopy is [verified in Lean](QuarterRetract.lean). [Exact checks](test_quarter_gate.py) exercise the
[replacement algorithm](quarter_gate.py) and the boundary path.

## Missing probability and quantitative row bounds

Both component statements extend to nonnegative matrices with row sums
at most one (substochastic matrices), still with N ≥ 3. Complete P by
adding a final column of deficits and a final absorbing row e_(N+1).
The completed determinant equals det P by block triangularity.

Apply the open-set row homotopy above in the original rows first.
Replacing any such row by the absorbing row gives determinant zero,
so it cannot be the chosen replacement. Interpolation preserves the
fixed last row and the deficit convention. Deleting the added coordinate
therefore gives a strong deformation retraction onto the original N!
permutations. For a positive closed cutoff, the same argument excludes
the absorbing choice for any nondecreasing replacement. Three-cycle
paths still apply. This treats one common lost outcome. It makes no
claim about accessible memory in an environment retaining extra labels.

There is a sharper local constraint. For any two distinct rows with
entry caps a and b, we have |det P| ≤ ab. Expand along any third row.
Each minor keeps both caps, and deleting a column can only reduce the
row sums. The weighted absolute sum is at most ab by induction from
the two-by-two case. Thus if one row has cap 1/2 and |det P| > 1/4,
every other row has a unique majority of size at least 2|det P|.

This bound is attained. The rows (1/2,0,0), (0,4/5,1/5), (0,0,1)
give determinant 2/5 and second-row maximum 4/5. Restoring the missing
half to the first row's last column gives a stochastic equality case.

While keeping the diffuse row fixed, replacing another row by its
majority vertex also preserves the strict signed threshold. Indeed,
for majority p in column k, subtract (2p−1)e_k. The residual row has
cap 1−p and the determinant contribution has magnitude at most (1−p)/2.
The majority vertex must then contribute signed determinant above 1/4
before weighting. Repeating proves that these majority columns are
distinct, since duplicate vertex rows would have zero determinant.

[Lean](DiffuseRows.lean) verifies the general two-cap bound by Laplace
expansion, its quarter and majority consequences, the single majority
replacement and the stochastic completion with unchanged determinant.
The connected-family proof below builds on these results. The [exact checker](quarter_gate.py) accepts
substochastic inputs with allow_loss=True and defaults to unit row sums.

## A matrix proof of uniqueness and continuity in Lean

[UniqueRow](UniqueRow.lean) proves existence and uniqueness for any
chosen row of a nonnegative matrix with row sums at most one and
σ det A > 1/4, for either sign σ. Its size is n+2 for arbitrary n.
The proof uses a second application of majority rounding in place of
enumerating the full midpoint expansion.

1. If i and j both work, use their midpoint in the chosen row r.
   Round all other rows to their majority vertices while preserving
   the strict threshold (freeze). Call this matrix D.
2. By linearity one of the two fillings of row r in D has positive
   signed determinant. Call that column i. Every other row of D is
   a coordinate vector, so none occupies i and some row k occupies j.
3. Return to A with row r filled by j. Zero the entry in column j of
   row k by subtracting a multiple of row r. The determinant is
   unchanged. The remaining row v has every entry below 1/2 because
   its original entry in column j exceeded 1/2.
4. Keeping v fixed, freeze the other rows again. The resulting signed
   determinant must still exceed 1/4. Expanding along the missing
   column i shows it equals minus vᵢ times the positive signed
   determinant from step 2 (displace). This is impossible.

Existence follows from the linear expansion along r and its row sum
bound. The theorem connectedChoice also shows that one index works
throughout any nonempty preconnected parameter space with continuous
matrix entries and a fixed strict signed threshold. It uses openness
of the inequality and uniqueness to prove local constancy.

## Strong deformation retraction in Lean

[QuarterRetract](QuarterRetract.lean) treats both signs in a single
space. The dimension parameter k gives matrices of size k+2. Set
full to true for stochastic matrices and false for substochastic ones.

The theorem strongRetract constructs a continuous end map into the
permutation subset and a Mathlib HomotopyRel from the identity to
that map, relative to the permutation subset. At every time the map
lands in the subtype with |det| > 1/4. The proof concatenates one
interpolation per row. Nonsingularity makes the final row labels
injective, hence bijective.

The theorem contracts applies this homotopy to any continuous family
from a nonempty preconnected space with a chosen point. Its final
image is finite and connected, hence constant. In particular every
loop contracts inside the strict region.

## Closed thresholds in Lean

[QuarterClosed](QuarterClosed.lean) proves that for 0 < c ≤ 1/4,
two matrices with |det| ≥ c are joined within that region exactly
when their determinant signs agree. Both signs occur in every size
at least two, for stochastic and substochastic matrices.

A path can choose a row vertex preserving the signed bound at each
step without making those choices continuous across starting points.
Three-cycle paths then connect permutations of equal parity. Their
minimum absolute determinant is 1/4, so equality matters. This proves
path connectivity within each sign without asserting contractibility.

## In size three each closed component has the homotopy type of a circle

Here is a direct strong deformation retraction for 0 < c ≤ 1/4.
Work first with positive determinant. For substochastic matrices divide
each row by its sum, interpolating from its original scale to the new
scale. Each sum is positive by nonsingularity. This only increases the
determinant and fixes stochastic matrices. A fixed row swap transports
the entire construction to the negative component.

For a stochastic A, average its three simultaneous cyclic relabellings
of rows and columns. The resulting B has rows (x,y,z), (z,x,y),
(y,z,x), where (x,y,z) is a probability vector. With indices modulo
three put D = ∑ₖ (∑ᵢ Aᵢ,ₖ₋ᵢ − 1)² / 6. Direct expansion gives

    det((1−t)A+tB) = det A + t(2−t)D.

Thus the straight path stays above the cutoff and fixes every such
circulant. This step matters because convex averaging in general can
destroy invertibility.

Now move the probability vector radially away from u = (1,1,1)/3.
Writing v = (x,y,z) and m = min(x,y,z), vary r linearly from 1 to
1/(1−3m) and use u+r(v−u). The denominator is positive because the
centre has determinant zero. The endpoint has entries (vᵢ−m)/(1−3m),
so it lies on the perimeter. The whole segment is in the triangle,
and the determinant scales by r². Boundary points stay fixed.

Every edge has determinant 1/4 + 3(x−1/2)² up to cyclic labelling.
Hence the entire perimeter survives, even at equality. Concatenating
the three continuous stages gives the claimed retraction. Winding once
around that triangle cannot contract, since a contraction would retract
to one on the perimeter itself. Each sign component therefore has
fundamental group ℤ. This conclusion is specific to size three.

[QuarterCircle](QuarterCircle.lean) verifies the determinant identities,
the averaging bound and the radial scale bound. [QuarterLoop](QuarterLoop.lean)
assembles a Mathlib HomotopyRel on the positive stochastic region for
every c > 0. Its target consists of circulants with minimum first-row
entry zero. The perimeter theorem proves that for c ≤ 1/4 these are
exactly the full triangle boundary in circulant coordinates.

## Integer winding and finite records

[QuarterWinding](QuarterWinding.lean) proves the circle identification
and fundamental group calculation for positive stochastic matrices.
For a circulant with first row (x,y,z), read the direction of the
complex number (x−z)+i(y−z). To go back, take the real and imaginary
parts of a unit complex number, append zero, subtract the smallest of
the three entries from each, and normalise to sum one. This gives a
continuous bijection from the compact circle to the Hausdorff rim.

The theorem winding transports Mathlib's circle winding isomorphism
through the homotopy equivalence. At every admissible base matrix
and every 0 < c ≤ 1/4 the group of based loops modulo homotopy in
the region det ≥ c is isomorphic to the integers under addition.

The theorem infiniteFiber shows that any function from those classes
to a finite record has at least one value shared by infinitely many
classes. Even an encoder given the whole class has this limitation.
The theorem allows arbitrary continuous loops. It supplies neither a
dynamical law realising them nor a bound at fixed speed and duration.
The row normalisation and transport to negative sign remain written
arguments.

## A sharp speed and sampling limit

Take a continuously differentiable three-state stochastic matrix path A
with det A ≥ c > 0. Measure speed by the Frobenius norm of its derivative,
bounded by V. Over duration T the net change of a lifted angle satisfies

    √(2c) |Δθ| ≤ VT.

To read this angle, average A cyclically as above and let (x,y,z) be
the first row of the average. Use the polar angle of

    U = (2x−y−z)/2,    W = √3 (y−z)/2.

Indeed U²+W² = det A + D ≥ c. These coordinates therefore have a
continuous differentiable angle lift on an interval. Locally choose
a branch of argument away from the origin and patch consecutive
branches by multiples of 2π. The radial stage of the retraction rescales
(U,W) positively and averaging leaves it unchanged. On the perimeter
the change from (x−z,y−z) is upper triangular with positive diagonal.
Straight interpolation to the identity stays invertible, so the two
readouts have the same winding.

For any velocity B the squared Frobenius norm is at least twice
U(B)²+W(B)². In polar coordinates this gives V² ≥ 2(r′²+r²θ′²).
Apply the mean value theorem to θ. For a loop, |winding| is therefore
at most floor(VT/(2π√(2c))). At c = 1/4 a turn costs at least √2 π
in speed times duration. This is a geometric bound with no energy units.

For 0 < c ≤ 1/4 put r = √c. The circulant with first row

    (1+2r cos θ, 1−r cos θ+√3 r sin θ, 1−r cos θ−√3 r sin θ)/3

has determinant c and speed √(2c) per radian. It attains the bound
at constant angular velocity. Repeating this loop realises every
integer in the bound at its starting matrix. Other fixed basepoints
may require additional travel.

**Exact sampling.** If each gap Δt satisfies VΔt < π√(2c), the
increment lies strictly between −π and π. Exact endpoint matrices
give it modulo 2π, hence uniquely. Sum the increments to recover
winding. At equality the paths from angle 0 to π and 0 to −π have
identical endpoint matrices. Appending the same return half-turn gives
two closed histories differing by one winding. The sharp threshold
concerns worst-case exact sampling with a known speed bound.

[QuarterSpeed](QuarterSpeed.lean) proves the projection inequality,
differentiated bound and mean value estimate given a differentiable
polar lift. It checks the extremising family, its derivative and endpoints,
and uniqueness given congruent increments. [QuarterReadout](QuarterReadout.lean) verifies
that the normalised (U,W) measurement is itself a homotopy equivalence
for 0 < c ≤ 1/4. The theorem loopBijection proves that its induced map
on based loop classes is bijective at every base matrix. Thus a detector
using these two coordinates preserves exactly the topological distinction
used by the speed argument. This concerns continuous readout. [QuarterLift](QuarterLift.lean)
constructs a continuous real angle lift for every path and proves that
the integer winding is exactly (f(1)−f(0))/(2π) for every such lift
of a loop. Its coordinates theorem gives the polar equations with
positive radius. [QuarterTravel](QuarterTravel.lean) proves differentiability of
the lift locally using the sine of the angle difference from the current
point. This avoids any global choice of a principal argument. Its travel
theorem directly bounds the signed integer winding of a continuous loop
on [0,1] with differentiable entries on (0,1) and Frobenius speed at most
V. Neither a lift nor its derivative is required as input. [QuarterSample](QuarterSample.lean) now applies this calculation
on each open sampling gap of a single continuous lift. The unit interval
is used throughout. For other durations scale the speed budget accordingly.

## How much noise can a winding record tolerate?

Let R = √(2c), with 0 < c ≤ 1/4. Suppose each observed matrix is
within Frobenius distance ε < R of its true value. Set δ = arcsin(ε/R).
Errors may be adversarial and correlated. Compare two loops starting
at the same matrix with the same initial angle lift and the same
observations. Their winding must agree if every gap satisfies

    V Δt / R + 2δ < π.

This guarantees uniqueness among compatible histories. It does not
require the observed matrices themselves to be stochastic.

For two candidates A,B at one sample with angles a,b, the projection
bound and lower radial bound give

    4c (1−cos(a−b)) ≤ ‖A−B‖² ≤ 4ε².

Hence cos(a−b) ≥ cos(2δ). The difference of lifted phases must lie
within 2δ of a multiple of 2π. Between samples this difference changes
by strictly less than 2π−4δ, too little to cross the gap to the next
allowed interval. Starting at zero it stays in the central interval
at all sample times. At loop closure it is a multiple of 2π, hence zero.

**Sharpness with a common basepoint.** Use the wheel above at r = √c.
From angle zero take opposite paths to ±δ, then to ±(π−δ), then to ±π.
Use the midpoint of the two matrices at each observation. At angle
pair ±t the error is R |sin t|. Subdivide the initial and final arcs
as finely as needed, keeping all their errors at most ε. In the middle
take a single gap of angular size π−2δ. Both matrices now finish at the
same point at ±π. Append the same positive half-turn, sampled finely
and exactly. One loop winds once, the other zero times. The paths are
piecewise smooth with bounded speed. For δ = 0 omit the zero-length arcs.

Repeating this construction m times yields a single observed sequence
compatible with m+1 distinct total windings. With exact samples alone
the ambiguity would disappear at the same cadence whenever δ > 0.

[QuarterNoise](QuarterNoise.lean) proves the chord bound, uniqueness
for finite sequences of lifted angles obeying the step constraint,
and the two critical observations at equality. QuarterSample.uniform proves the full
uniqueness implication for two continuous matrix loops based at the
same matrix with the same noisy observations. Entries must have bounded
Frobenius speed and be differentiable inside each gap. Velocity may
jump at an observation. The theorem concludes a homotopy fixing the
endpoints inside the admissible matrix space. The deformation itself
need not obey the observation or speed constraints. Closing
and repeating the paths are written constructions.

## Exact worst-case number of winding labels

For each sampling gap choose a nonnegative integer kᵢ such that

    V Δtᵢ / R + 2δ < (kᵢ+1)π,       K = ∑ kᵢ.

The smallest choice is the floor of the left side divided by π.
In particular a gap at the first threshold counts once. Two histories
with the same observations and common initial lift differ in final
winding by at most K. Hence at most K+1 integers are possible and
**winding modulo K+1** suffices as a supplementary record. This means
⌈log₂(K+1)⌉ bits in a fixed-length binary field. An encoder must have
access to the true winding or equivalent information to supply it.

To see the bound, suppose the difference of lifts is at most
2πm+2δ before a gap. After the gap it is strictly below
2π(m+kᵢ+1)−2δ. The cosine bound excludes the open interval between
2π(m+kᵢ)+2δ and that upper limit. Induct and exchange the histories.
At closure the difference is an integer multiple of 2π.

**Sharp over schedules of total K.** On the radius √c wheel, start at
angle zero. In one long gap move to (2w−K)π for any w from 0 to K.
All endpoints coincide as matrices. Next advance by Kπ in L equal
steps with Kπ/L < π−2δ. Every sample is identical across choices,
including the final matrix at lifted angle 2πw. The first angular
budget is Kπ and the others are strictly subcritical. Thus any code
recovering the integer from the samples and an extra label requires
K+1 labels in the worst case. A particular record can need fewer.
For m gaps at the first threshold and all others strictly below it,
the earlier repeated construction also reaches this upper bound.

[QuarterCapacity](QuarterCapacity.lean) verifies the span, finite
count, residue decoder, sharp schedule and label lower bound for
sampled lifts. The admissibility test uses the relaxed fits predicate
from QuarterNoise. Its upper bound therefore also holds with entrywise
nonnegativity imposed. The witnesses are the explicit wheel matrices,
nonnegative for 0 < √c ≤ 1/2 by wheelNonneg. Joining successive
angles at constant speed and converting labels to bits are written steps.

## Exact ambiguity for a fixed sampling schedule

Fix gap budgets gᵢ = VΔtᵢ/(πR) and tolerance d = δ/π in [0,1/2).
Consider closed piecewise smooth histories with a common starting
matrix, allowing any observed record and any shared basepoint.
For positive three-state stochastic matrices with det ≥ c and
0 < c ≤ 1/4 the maximum number of compatible winding integers is

    1 + D,    D = min(floor(Hₙ), 2 floor((∑ gᵢ)/2)).

Compute H₀ = 0. At each sample put x = Hᵢ + gᵢ and set

    Hᵢ₊₁ = min(x, floor(x+d) + d).

The gap order matters. At ε = R/2 we have d = 1/6. Each row uses
the same five durations and permits the same total travel.

| Gap budgets in units of 1/6 | Maximum compatible windings |
|---|---:|
| 4, 1, 1, 2, 4 | 1 |
| 4, 4, 2, 1, 1 | 2 |
| 1, 4, 2, 4, 1 | 3 |

Across all 30 distinct orders, three guarantee unique winding, 26
admit at most two and attain two, and only (1, 4, 2, 4, 1) admits three.
The three unique orders place the two longest gaps first and last.

**Upper bound.** For two lifts let h = (θ₁−θ₂)/(2π). Initially zero,
it increases by at most gᵢ per gap and must lie within d of an integer
at each sample by the chord bound. The recurrence chooses the largest
allowed value at or below x. Thus hₙ ≤ Hₙ. At closure hₙ is an integer.
Each individual absolute winding is at most floor((∑ gᵢ)/2), giving
the second cap. For example a single half-turn budget cannot hide a
full winding of a closed loop even if the relative phases can separate
by a full turn.

**Attainment.** Clip H at D to obtain a nondecreasing sequence h.
Clipping keeps each value in an allowed band and each increment
between zero and gᵢ. In units of π use the two wheel angles m ± h,
starting at zero. For even D keep m zero. For odd D distribute one
unit of increase in m over the spare gap capacities gᵢ−Δhᵢ. This
is possible because the second cap is even, so ∑ gᵢ ≥ D+1 in that
case. Both final angles are even integers in these units. Each path
obeys its gap limits under linear interpolation. Observe the midpoint
of the two wheel matrices at every sample. Each error is
R |sin(πh)| ≤ ε by direct subtraction of the wheel entries.

For j = 0,…,D take the pointwise minimum of the lower lift shifted by
2j and the upper lift, in units of π. It obeys the same speed bound,
uses one of the same two matrices at each sample and realises the jth
intermediate winding. Hence the count is attained, and the optimal
worst-case supplementary label for this schedule is winding modulo D+1.
The count concerns distinct final windings, not all individual paths.

[QuarterSchedule](QuarterSchedule.lean) verifies the lifted interval
property, the cosine-to-band implication, the recurrence upper bound,
attainability of the clipped half-difference and the individual turn
limit. QuarterSample.distinguish verifies that Hₙ < 1 suffices for
uniqueness directly from the two matrix paths and the observed record.
[QuarterPair](QuarterPair.lean) proves the sampled converse.
For every natural D satisfying the reach and closure bounds, realize
constructs a single observation sequence admitting D+1 consecutive
integer windings. Each witness consists of actual wheel samples with
bounded matrix errors and lifted angular increments. The theorem valid
checks admissibility for 0 < r ≤ 1/2. The common mean angle uses the
accumulated spare travel, capped at D modulo 2 in half-turn units.
[QuarterInterpolate](QuarterInterpolate.lean) proves the continuous
extension. The theorem commonRecord constructs one noisy record for
every D satisfying both bounds. Each of D+1 consecutive winding numbers
is realised by a continuous loop with the same base matrix and the
required speed bound on every open gap. The proof interpolates lifted
angles linearly, differentiates the resulting matrix entries, then
identifies the integer from the measured phase. It assumes strictly
increasing sample times. The derivatives may jump at sample times. [Exact rational witnesses](quarter_schedule.py)
implement the construction. [Tests](test_quarter_schedule.py) compare
against independent paired grid enumeration and check the resulting
matrix observations numerically.

### Formal scope of the fixed-schedule result

[QuarterExact](QuarterExact.lean) combines the bounds and construction.
Set c = r² with 0 < r ≤ 1/2, use strictly increasing times from 0 to 1,
and bound the Frobenius error by √(2c) sin(πd) for 0 ≤ d < 1/2.
The theorem bound limits the winding difference for every pair of loops
with the same base matrix and record. Theorem exactSpan characterises
the attainable consecutive spans. Theorem maximalRecord proves that
there exists a base matrix and a single record whose compatible integers
are exactly an interval of width D. A specific base matrix or a specific
record may admit fewer windings. These are worst-case statements and
do not assign probabilities to the histories.

## Optimal placement of a fixed number of samples

Suppose both endpoints are sampled and there are n interior samples.
Keep d = δ/π and write S = VT/(πR) for the total angular budget in
half-turns, λ = 1−2d. With unrestricted nonnegative gaps, the smallest
worst-case winding span over all schedules is

    D* = min(2 floor(S/2), max(0, floor(S−nλ))).

Add one to get the number of possible windings in the worst case.
For S < 2 loop closure already forces zero winding. For S ≥ 2 the
necessary and sufficient condition for unique winding is S < 1+nλ.
Equality can already hide a turn. The result assumes a known common
basepoint and a bound on speed throughout the observation window.

**Proof.** Each of the first n snaps discards at most λ. On the
last step a snap cannot move a value at or above an integer below
that integer. Consequently H at the endpoint can be below K+1 only
if S < K+1+nλ. Conversely take n+1 weights, initially all λ. Add d
to the first and d+K to the last, including both additions when n=0.
Scale by S/(K+1+nλ). When this factor is below one, each interior
sample leaves H at most d and the final value is below K+1.
The closure cap is independent of the placement. This proves the
formula using the previous fixed-schedule construction.

**Example.** At S = 2 and measurement error ε = R/2, two interior
observations suffice. Equal spacing allows a worst-case pair of
windings. Gap weights 5, 4, 5 instead put observations at 5/14 and
9/14 of the total duration and guarantee unique winding. No additional
observation, speed reduction or noise reduction is needed in this model.
At zero noise the unique-recovery weights are equal.

[QuarterDesign](QuarterDesign.lean) proves the exact threshold for the
recurrence and its closure-capped diameter. QuarterInterpolate.commonRecord
supplies the continuous lower-bound witnesses for positive gap lengths.
[QuarterTiming](QuarterTiming.lean) turns positive weights into
strictly increasing times by normalising their partial sums. This
also works at zero speed because the weights are independent of V.
Theorem designIff proves the necessary and sufficient condition for
a schedule limiting all compatible pairs of continuous loops to a
winding difference of at most K. Theorem uniqueIff specialises to
K = 0, including the S < 2 branch. Here V is the speed bound on the
unit interval. Both endpoints are observed and the times are selected
in advance. The function design
in [quarter_schedule.py](quarter_schedule.py) returns optimal rational
gaps and the label count. [Tests](test_quarter_design.py) compare
6,216 grid schedules and check the example by paired enumeration.

## Can feedback improve the worst case?

[QuarterAdaptive](QuarterAdaptive.lean) proves that every winding span
guarantee attainable by deterministic causal timing is attainable with
a fixed schedule. The result applies to this three-state model with
bounded adversarial error, a fixed observation count and both endpoints
included. At each step the next time can depend on the entire earlier
matrix record. The policy must produce strictly increasing times for
every input record. It has no other input from the hidden trajectory.
The initial matrix is common to the candidate loops.

The quantifier order matters. A record constructed after seeing a
fixed schedule could change that schedule if fed to an adaptive policy.
To rule out a guarantee of span K, fix D = K+1 in advance. If the fixed
guarantee is impossible then every schedule has capacity at least D.
The paired construction uses only elapsed gaps, d, r and this fixed D
to produce its next observation. It clips the running reach at D and
uses the cumulative spare motion for the common phase.

Consequently the policy and record can be evaluated in alternating
order. The theorem feedback constructs a record Y equal to the paired
record for the schedule selected from Y itself. The proof extends a
consistent prefix one entry at a time. Both extreme loops then generate
the same noisy record, so the policy uses the same times on both and
their winding difference D violates the proposed guarantee.

The converse uses a policy that ignores observations. The theorem
adaptiveIff transports the exact fixed-schedule criterion unchanged.
This leaves open expected error under a prior, private randomisation
against an oblivious adversary, and active interventions that change
the dynamics. No general limitation on adaptive sensing follows.

## When an early observation tells you when to look

Take m ≥ 2 equally likely slots j = 0,...,m−1 and an independent fair
bit b. The goal is to recover the winding b. Let s(u) be 3u²−2u³ on
[0,1], extended by 0 before and 1 after. For 0 < r ≤ 1/2 use wheel(r,θ)
with t in [0,m+2] and

    θ(t)/(2π) = (j/m)(s(t)−s(t−1)) + b s(t−2−j).

The cue returns to baseline. The event either stays still or turns once.
All loops have the same endpoints. Since s is C¹ with derivative at
most 3/2 and the ramps have disjoint interiors, the common Frobenius
speed bound after rescaling to unit time is 3π√2 r(m+2).

Sample at 1 to identify j, then at 2.5+j to see angle 0 or π. Two
observations suffice. Each fixed time distinguishes at most one pair,
since a completed turn is invisible in the matrix. Thus k fixed samples
score at most m+min(k,m) correct out of 2m. Checking distinct midpoints
and guessing zero otherwise attains this. Independent randomisation of
a fixed schedule averages the same bound. Two slots allow a tie.
At 100 slots the comparison is 100% versus 51%.

The cue prototypes have minimum Frobenius separation 2√2 r sin(π/m)
and the bit prototypes have separation 2√2 r. Nearest-prototype decoding
therefore tolerates errors strictly below √2 r sin(π/m). The fixed upper
bound still applies to worst-case errors since zero error is allowed.
The increasing speed budget and shrinking noise margin matter when
comparing different m. The cue is a matrix observation with m possible
values, not a single bit.

[QuarterPrior](QuarterPrior.lean) proves the abstract counting bound,
attainment for k ≤ m, and adaptive success given the stated observation
properties. [QuarterCue](QuarterCue.lean) verifies those scores for the
actual wheel matrices, including arbitrary real fixed sample times.
It proves continuity of the angle and its endpoints, which differ by
2πb. The speed and numerical noise bounds remain paper derivations.
The Python test checks a finite grid. This prior restricts possible
histories, unlike the unrestricted worst-case result above.

### A sharp noise boundary for two observations

For m ≥ 3 and adversarial errors in closed Frobenius balls, perfect
deterministic two-observation recovery for every history is possible
exactly when ε < √2 r sin(π/m). This is a zero-error guarantee.
The threshold does not describe the average error above it.

Sufficiency follows from the two separations above. For necessity,
the first time is fixed. During the cue both bits give the same
matrix for each slot. Slots 0 and 1 have angular difference at most
2π/m because the cue amplitude lies in [0,1]. Their midpoint matrix
lies within √2 r sin(π/m) of both. This midpoint is an allowed noisy
reading, even at equality. It gives the same next time for both slots.
At least one slot is missed, so its two bits are indistinguishable
even with an exact second reading. QuarterCue.ambiguous formalises
this last step for any two slots sharing a first reading. Outside
the cue, at most one event window is active. Choose two other slots
whose first readings are both the baseline and apply the same argument.
The proof permits arbitrary real second times. For m = 2, checking
both midpoints directly works below the same threshold. At equality
every reading can be moved to the centre of the circle.

The noise model permits arbitrary additive matrix errors. Requiring
the noisy reading itself to stay on the original circle changes the
midpoint argument. This result concerns the specified loop family.
It does not limit arbitrary codes or systems with more observations.

The private verification command is
`bash private/check-oscillators-cloud.sh --quarter`. It checks the
committed DiffuseRows, UniqueRow, QuarterRetract, QuarterClosed,
QuarterCircle, QuarterLoop, QuarterWinding, QuarterSpeed, QuarterNoise,
QuarterCapacity, QuarterSchedule, QuarterDesign, QuarterReadout, QuarterLift, QuarterTravel, QuarterSample, QuarterPair, QuarterInterpolate, QuarterExact, QuarterTiming, QuarterAdaptive, QuarterPrior and QuarterCue modules in order
and audits all 164 public theorems for nonstandard axioms.
