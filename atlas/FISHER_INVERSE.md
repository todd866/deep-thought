# Can local readings reveal a distant change in curvature?

In the [trace-free quadratic family](GLOBAL_FISHER.md), three exact scalar
measurements at one nonzero point suffice. Two can fail even when the first
answer determines the second question. At the origin every directional
metric reading is blind to the added couplings.

The task is to decide whether the horizontal sectional curvature is ever
negative, knowing that it starts positive. The model family, base metric
and parameter coordinates are given. The strength and curvature at the
origin are unknown. One measurement means a squared horizontal tangent
length in a chosen direction. These are idealised metric data. No finite
sample estimator is assumed.

## Recover the curvature map

At (x,y) subtract the known base contribution u²+v²+(xu+yv)² from the
squared length of (u,v). The remainder is

    P a² + Q b² + 2R ab,     a = xu − yv,   b = yu + xv.

Here P,Q,R are the three entries of the coupling Gram matrix. The map on
directions rotates and scales, so at every nonzero point it is invertible.
Choose e = (x,−y), f = (y,x), and e+f. Divide all three residuals by
(x²+y²)². They give P, Q and P+Q+2R. This recovers the horizontal
curvature function throughout the parameter plane. Many populations of
couplings have that same Gram matrix. Their individual identities and
number are not recovered.

## Why two questions fail

Each nonzero residual query reduces by known scaling to a unit direction
in (a,b) space. Run any deterministic two-query strategy on the matrix I/4.
It receives 1/4 twice. Call its unit directions u and v. Negate v if needed
so c = u·v ≥ 0. The rank-one matrix wwᵀ with w = (u+v)/(2(1+c)) gives
exactly the same two answers. Its trace 1/(2(1+c)) is below one. Both
models start positive, but only I/4 leads to a negative region.

Both matrices can be realised with two saddle blocks. For I/4 take rows
(1/√2,0) and (0,1/√2). For wwᵀ take w twice. The lower bound concerns
unknown trace. If the trace is supplied, two well-chosen readings suffice.

## Precision changes the question

Consider diagonal matrices (1/2−t,t) and (1/2,0). They have the same trace.
For 0 < t < 1/2 every normalised directional response differs by at most t.
Only the first has a negative region. As t tends to zero that region moves
beyond every fixed disk. Thus no uniform positive error tolerance works over
the whole class, even given every normalised direction. This statement
concerns bounded errors on the normalised readings. With fixed noise in raw
unit tangent lengths, approaching the origin makes recovery harder because
the residual scales with squared distance from the origin.

Some observations are decisive despite error. If the true normalised readings
along the two coefficient axes and their unit bisector all lie within 25%
of the same positive level, the matrix has positive determinant. Reversal
follows under the positive-start premise. Measured intervals must fit wholly
within that band for this sufficient test to apply.

[Lean](FisherInverse.lean) checks the metric factorisation, reconstruction,
normalisation, adaptive obstruction, finite precision example and certificate
using the preceding algebraic curvature model. The Fisher and Gauss geometry
remain paper steps. Run `sh atlas/check-fisher-inverse.sh` and
`sh atlas/check-tests.sh -p '*fisher*.py'`.
