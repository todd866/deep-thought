# What can a common detector learn about two routes?

Take two equal-length forward rotor chains driven by the same source.
Prepare corresponding rotors identically at any of phases 2, 5, 9 or 12.
At update zero the source must be outside that set. All its subsequent
values are unrestricted. Compare the endpoint readings side by side on
the same update count. The detector is passive and the branches do not
interact. There are no correction gates.

**Two routes give identical endpoint phase sequences for all time if and
only if they contain the same number of clock disagreements.** This holds
for each permitted preparation and source history. Even changing the
common preparation or probing repeatedly with different permitted inputs
cannot locate those disagreements by the endpoint alone.

## An observable difference despite equal terminal clock phase

At distance D the first departure from the prepared set occurs at
update D+F, where F counts disagreements. For example, a route with
two changes of clock phase returns to its original clock parity.
It still gives a two-update delay against a uniform route. The detector
can compare both events with a single clock. Shifting the common origin
does not change that interval.

[SlipJunction.front](SlipJunction.lean) proves the onset. Theorem delayed
shows the entire phase trace after shifting by F agrees with the uniform
route up to a half-turn, which preserves the binary neutrality test.
The extra steps before a site first moves under nonneutral input only
add half-turns. On moving updates the sender holds precisely where
the two sample conventions can differ.

Theorem full_phase strengthens this for equal counts. The endpoint moves
on the same updates, sees the same binary controls at those updates,
and starts at the same phase. Its full phase therefore agrees without
any time shift. Theorem record_count counts exactly m+1 phase histories
at distance 3m+1 for the triple layout. Every count from zero through m
is realised, for example by changing phase at the first k boundaries.

## Information left unresolved

With a fixed first clock, the m choices of whether to toggle at each
boundary determine the layout uniquely. Thus 2^m layouts collapse to
m+1 records. A record with k disagreements represents exactly C(m,k)
layouts by choosing their positions. For 100 boundaries and 50 changes
that is approximately 1.01 × 10^29 layouts with an identical infinite
endpoint history. The binomial interpretation follows from the layout
encoding. The formal count concerns distinct histories.

This makes the [two-route obstruction](SLIP_RESLICE.md) observable in a
specified comparison experiment. It does not establish feedback around
a closed loop, geometric curvature of spacetime or generic invisibility
under other preparations. Measurements inside either branch could
distinguish arrangements that the endpoint cannot.

Run atlas/check-slip-junction.sh and python3 -B -m unittest atlas/test_slip_junction.py.
The tests compare the full finite timer permutation across multiple
counter cycles, including all five-site prepared tails, all layouts
through eight timing bits for sampled inputs, and four 302-site routes.
