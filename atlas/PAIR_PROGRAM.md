# What computation fits in a minimum undirected memory?

For an even alphabet, every [paired-port memory](PORT_PAIRS.md) at
minimum size has an exact computational form. Sample the internal state
at successive blank displays. After relabelling the preparations, the
update is

    (x, +) ↦ (P x, +)
    (x, −) ↦ (P⁻¹ x, −).

P can be any permutation of half as many labels. A run follows one
orientation. Its opposite exists in the same device. It need not be
active simultaneously. Choosing which side to call positive is arbitrary
on each component.

## A six-message example

Choose P cycling A, B, C and promise two visits per message. A run
from the A+ preparation has these displays

    blank  A+ A+  B− B−  blank  B+ B+  C− C−  blank  C+ C+  A− A−  blank

The blank preparations progress A+ → B+ → C+ → A+. Starting instead
from A− gives A− → C− → B− → A− at blanks. Each blank looks identical
to an observer. The next reading identifies its preparation. The
device has 30 ports, or 15 sites. A three-cycle alone cannot be the
entire program at this capacity. Its inverse needs a partner cycle.

## Where the two operations come from

A site pairs its ports by R. Links pair ports by S. Neither pairing has
fixed points. The traversal F = S ∘ R is assumed. Each of m distinct
messages has one designated starting port, initially blank, followed
by N ≥ 1 readings of that message. A site displays the same label
from either port. At exactly m(2N+1) ports the earlier counting bound
leaves no spare port.

1. All blanks are preparations. R therefore pairs the messages at their
   blank starts by an involution B without fixed points.
2. The N visible sites of every message form a path. Only its far end
   remains available for another link. Those links pair the messages by
   a second involution U without fixed points.
3. After showing a for N visits, the path follows the U(a) arm backwards
   for N visits. At step 2N+1 it reaches the B(U(a)) preparation. The
   clock period between blanks follows from the wiring. No periodic
   schedule or second message was specified.

The resulting computation on messages has the same two-pair structure
as the original network. A binary orientation on the messages flips
under B and U individually. Their product preserves it. B exchanges
the two sides and conjugates the product to its inverse. Conversely,
given any finite permutation P, let B swap the signs and let U apply
P or its inverse according to the sign before flipping it. The two
pairings realise the desired program at minimum size.

An equivalent finite test is that cycles of each length occur an even
number of times, including one-cycles. Pair equal-length cycles and
index the second in the reverse order to get the displayed form.
This cycle-count reformulation is a paper consequence.

## Scope and verification

The result concerns autonomous iteration of a fixed finite bijection.
The program is encoded in the links. There is no account here of how
a physical system selects those links, supplies traversal or selects an
initial direction. Odd alphabets require an extra port beyond the count
used in this theorem. The classification need not hold with spare ports.

[Lean](PairProgram.lean) verifies the forced block trajectory, matching
construction, normal form and repeated execution. Run
atlas/check-pair-program.sh for 11 audited theorems and python3 -B -m
unittest atlas.test_pair_program for independent checks. The tests
compare all permutations through eight labels with matching products,
wire all matching pairs through six labels at three lifetimes, and
enumerate arbitrary links at three small capacities.
