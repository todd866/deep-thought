# A discontinuity in guaranteed phase discrimination

Take six harmonic readouts and allow any four to fail. Two candidates
can each drift by δ before observation. Each surviving reading can then
move independently by ε. Errors lie in closed intervals on the circle.
The receiver knows which channels survived. We optimise the separation
of the two input messages before the failures are known.

| Per-reading error ε | Orders 3,5,7,11,13,32 | Orders 1,3,5,7,11,32 |
|---|---:|---:|
| 0° | 90° | 90° |
| 3° | 89.4° | 89° |
| 3.99° | 89.202° | 88.67° |
| 4° | 62° | 88⅔° |
| 5° | 17° | 17° |

Entries are suprema of guaranteed source drift δ. Equality permits confusion.
The frequency sets have the same size, maximum order and pairwise gcds.
Their ranking reverses as precision changes.

## What Lean proves

All formulas here use turns. For any nonempty finite family of surviving
pairs (a,b) with coprime positive orders a ≤ b and b ≥ 2, assume
2ε(a+b) < 1 for every pair. Let B be the smallest b. For N ≥ 2 messages,
a code robust to every pair exists exactly when

    δ + ε/B < 1/(2N).

To see why, suppose the post-drift phase difference z looks close to
zero on both channels. Lift the b reading to the shortest displacement y
with b y = b z. Then ‖y‖ ≤ 2ε/b. The residual z−y is killed by b.
If nonzero, its a reading has norm at least 1/b by coprimality. But the
triangle inequality bounds that norm by 2ε(1+a/b), strictly smaller.
Conversely every displacement of size at most 2ε/b fools both channels.
The source uncertainties add another 2δ to the ambiguous distance.
The circle packing bound and uniform spacing finish the proof.

JointNoise.six specialises this to the first design below 4°. JointNoise.cliff
proves that at 4° even without drift a difference of 56° can fool orders
13 and 32. Their residual differences are +8° and −8°, so the two possible
readouts meet at their midpoints.

## What the exact interval calculation adds

For each order h, the ambiguous phase differences lie within 2ε/h of
multiples of 1/h. Intersect these closed intervals for each surviving
pair and union over pairs. The best separation lies at the centre of the
largest remaining gap. Its width divided by four gives the supremum δ,
since the two sources can approach each other by 2δ total.

At 4° the first design's bad set consists of the arc within 1.6° of zero
and two isolated points at 56° and 304°. The largest gap is 248°, giving
62°. The left limit is 89.2°. The discontinuity is in a worst-case
guarantee. It does not imply an abrupt jump in a stochastic error rate.
The table comes from exact Python arithmetic. The follow-up
[Lean proof](NOISE_CLIFF.md) also verifies the 62° cutoff at 4° for the
first design and extends the argument to an infinite family.

Run atlas/check-joint-noise.sh and atlas/check-harmonic-jitter.sh for axiom
audits. Run python3 -B -m unittest atlas/test_joint_noise.py for the interval
checks, including all coprime pairs of distinct orders up to 17.
