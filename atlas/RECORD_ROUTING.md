# How much simultaneous routing does a third spatial coordinate buy?

Put n input ports at (0,i,0) and the same row of outputs at (2n,j,0),
numbered from zero. Each input connects to a distinct output. A route
moves continuously forward through the slab. Its parameter measures
position along the slab. No propagation time is specified.

In the plane, reversing the order requires n separate batches of
nonintersecting routes. In three dimensions every permutation fits
in one batch. For the construction below the distance between any two
wires is at least 1/√6 in port spacings, uniformly in n. Thus tubes of
radius strictly below 1/(2√6) around distinct centrelines are disjoint.

## The planar obstruction

Within a batch the transverse coordinates are continuous functions
of longitudinal position, with each route meeting each cross section
once. An inverted pair changes the sign of its difference and must
meet by the intermediate value theorem. When no pair is inverted,
straight interpolation works. Every pair in a reversal is inverted,
so assigning distinct batches is necessary and sufficient.

Batches allow the paths to be reassigned between uses. If all channels
must remain physically present at once, a planar reversal is impossible
under these assumptions. The argument excludes crossing switches,
signals sharing a wire, alternative encodings and paths leaving the slab.

## Fixed clearance with aligned endpoints

For input a and output b join the following three points by two segments.

    (0,a,0)  →  (n,0,b)  →  (2n,b,0)

The middle row runs perpendicular to the two end rows. Compare arbitrary
points on two first segments with parameters t and u, and let X,Y,Z be
the absolute coordinate differences. Unit spacing of sources gives
1−t ≤ Y+X. Unit spacing of destinations gives t ≤ Z+X. Therefore
1 ≤ 2X+Y+Z and the squared distance is at least 1/6. The parameters can
differ, so this is clearance between whole paths.

For two final segments the sum of transverse coordinates is the output
label. For points on opposite sides of the join, each point's vertical
distance from its middle port is bounded by its longitudinal distance
to the join. In both cases squared separation is at least 1/2.

The universal constant for this construction is sharp. Swap the two
highest ports and compare first-segment positions at (1±1/(3n))/2.
Their squared distance is 1/6 + 1/(3n) + 1/(2n²). Lean checks the
formula and arbitrary approach to 1/6. Other layouts may do better.

## What this says about registration

This supplies a minimum dimension for universal simultaneous routing
in this specific class. It presupposes ports, their ordering and the
need to preserve separate channels. No registration or irreversible
write follows from routing alone. A batch is a scheduling unit, not a
derived time dimension. The box grows with n, each wire has length
of order n, and every higher dimension can reuse the same layout.
A physical optimum would need an independent model of space, latency,
noise and maintenance costs. The squared-length identity in Lean covers
the first segments alone and carries no thermodynamic interpretation.

[Lean](RecordRouting.lean) · [Checker](check-record-routing.sh) · [Exact rational tests](test_record_routing.py)
