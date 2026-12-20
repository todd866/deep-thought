# Two local readers can share seven labels

In the [scalar model](SIDE_RECORD.md), a bit b shifts a real offset v
to v+b. The reader sees this value with absolute error strictly below δ.
A separate encoder sees the offset, without the bit. Now the encoder
sees two arbitrary offsets together and broadcasts one label. Each
reader gets that label and only its own noisy scalar reading. The bits
and errors can vary independently.

At δ = 1/14, separate encoders need three labels each, hence nine
possible pairs. A joint encoder needs **exactly seven**. That reduces
a fixed-length binary broadcast from four bits to three. It requires
joint access to the offsets and an error-free label channel. The
rings themselves need no interaction.

## Construction

Divide each period of length two into seven bins. Let i and j be the
two bin numbers modulo seven, computed by taking floor(7v/2). Find
k in 0 through 6 such that both residues

    (i − k) mod 7      and      (j − 2k) mod 7

lie in {0,1,2}. Seven overlapping three-by-three blocks cover all 49
cells of this periodic grid. Either choice works on an overlap.
Reader one sets t = k, reader two sets t = 2k. Given its own reading
z, each returns the parity of floor(z + 1/14 − 2t/7). Three consecutive
bins occupy 6/7 of a unit. The remaining 1/7 allows an error of 1/14
on either side.

## Why fewer labels fail

Fix the first offset x and collect the labels S(x) used as the second
offset varies. Each row must support a full scalar reader, so it needs
at least three labels. S(x) and S(x+1) must be disjoint since the first
reader could see the same value with opposite bits. With only six labels,
both sets must exhaust three labels apiece. A slight change in x still
conflicts with x+1, forcing its row to keep the same three labels.
Repeating small changes reaches x+1, contradicting disjointness.

The argument iterates. For n local readers, any positive uniform tolerance
requires at least 2^(n+1) − 1 shared labels. The [general construction](CYCLIC_BROADCAST.md) attains this bound
for every finite n at a positive, dimension-dependent radius.

## Why seven labels cannot tolerate more

If δ exceeds 1/14, offsets spaced by 6/7 or 8/7 have overlapping
opposite-bit reading intervals. The seven rows at x plus

    0, 6/7, 12/7, 4/7, 10/7, 2/7, 8/7

form a cycle of disjoint neighbours, including the last and first.
Each label appears in at most three rows. The 21 available incidences
are all required. Replacing the first row by its union with a sufficiently
nearby row preserves both neighbour constraints. There is no spare
incidence, so the nearby row must coincide with the first. Again this
forces equality a unit apart, which is impossible.

[Lean](SlipSchedule.lean) proves `broadcastLower`, `broadcastSeven` and
`sevenLimit`. [Exact tests](test_slip_shared.py) check every grid cell,
both bits per reader, negative offsets and bin boundaries. Run
`sh atlas/check-slip-schedule.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.
The lower bounds assume local readers. They leave open the case where
one decoder can pool both noisy measurements.
