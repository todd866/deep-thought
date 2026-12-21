# Local updates select a Fibonacci pattern

For the [critical drag model](SLIP_GAP.md), take an even ring of sites.
Before executing a motion, let each site revise its intended winding.
The prescribed endpoint allows every integer choice kᵢ, giving signed
displacement (−1)ⁱ(1/3 − kᵢ) turns. Zero is short, one is long.
The physical endpoint condition provides the integer choices.

For constant speed paths, link i and its phase cost 4b/3 plus 4b times

    D(x,y) = x² + xy + y² − x − y,

where x and y are neighbouring choices. This follows by substitution into
the quadratic drag law. D is a nonnegative integer. Twice D equals the sum
of u(u−1) for u = x, y and x+y. Let C be the sum of D around the ring.

## No suboptimal stopping points

Ask just one site at a time to adjust its proposed winding by a single
turn if that strictly reduces C. Compute H = 4x + left + right.

* If H < 0, increase x by one.
* If H > 4, decrease x by one.
* Otherwise leave it alone.

Changing by d costs d(H−2+2d) units. Each accepted update reduces C by
at least one, so every sequence of accepted moves has length at most
the starting C. Keep choosing eligible sites until none remain.

At a stopping point the minimum m and maximum M obey 4m+2M ≥ 0 and
4M+2m ≤ 4. Integrality forces 0 ≤ m ≤ M ≤ 1. A one must have two
zero neighbours. Conversely every binary pattern without adjacent ones
is stable and has zero excess. The restriction also applies across the seam.
The algebra works on fixed-point-free permutations. Even ring length
ensures the alternating physical signs close consistently.

## What selects a message?

From the same all-one plan, every nonempty legal pattern is reachable by
strict decreases. The last one cannot disappear. To construct an order,
start with the desired pattern, grow it backwards by adding adjacent ones
until the ring is full, then reverse the additions.

Visit each site once in a specified order, starting with all ones. A site
retains a one exactly when both neighbours were visited earlier. A later
neighbour is still one. Every earlier neighbour saw this site still active
and switched to zero. A single sweep therefore leaves precisely the local
maxima of visit rank. Under a uniform permutation each site survives with
probability 1/3 for rings with at least three sites, by symmetry of the
three ranks. Equal endpoint costs need not give equal selection frequencies.

| Ring size | Orders enumerated | Distinct outcomes | Least frequent | Most frequent |
|---:|---:|---:|---:|---:|
| 4 | 24 | 6 | 4 | 4 |
| 6 | 720 | 17 | 16 | 80 |
| 8 | 40,320 | 46 | 64 | 1,792 |

The last two columns count orders per individual outcome. A midpoint
snapshot of the resulting straight motion reads the selected pattern, as
in [SlipCode](SLIP_CODE.md). The timing of proposal updates and the timing
of executing the selected motion are distinct.

## Limits and verification

The local rule is an assumed discrete optimisation mechanism on planned
windings. Changing an already executed winding with fixed endpoints is a
different topological problem. This proof does not derive the updates from
continuous oscillator dynamics or include their physical cost. It also
does not establish persistent memory after the motion ends.

Run atlas/check-slip-relax.sh for 16 Lean statements. The independent
atlas/test_slip_relax.py checks all 19,208 single-turn changes on four
sites with initial choices from −3 to 3, and all 41,064 orders in the table.
