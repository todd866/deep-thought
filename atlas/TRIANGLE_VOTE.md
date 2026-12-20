# When a group decides too early

Nine members in three equal groups can read one collective bit despite
any four damaged links in this model. They need nine comparisons of three
links each and a total vote count. Counting a majority in each row first
can reverse the answer.

| Triangle votes by row | Votes for the original bit | Row decision |
|---|---:|---|
| Wrong, wrong, right | 1 | Wrong |
| Wrong, wrong, right | 1 | Wrong |
| Right, right, right | 3 | Right |

Five of nine comparisons are right. Two of three row decisions are wrong.
The distinction lost at the intermediate level is the margin of agreement.
Four link errors produce this example. No special pattern of hidden
individual states is required.

## Exact tolerance

Take three groups A, B, C of size q, with all cross-group links and no
within-group links. Use the [collective binary model](COLLECTIVE_GAP.md).
Assign one vote to each triangle Aᵢ, Bⱼ, Cᵢ₊ⱼ with addition modulo q.
Every link belongs to exactly one selected triangle. Its endpoints determine
the third index by addition or subtraction. XOR of the three link values
cancels all individual contributions, leaving the collective bit.

One error can spoil at most one vote. A strict majority succeeds whenever
2t < q² for t damaged links. Even a reader of the full network cannot
guarantee more. Colour A and B alike and C differently. Exactly q² links
are monochromatic, giving the matching [ambiguity bound](CollectiveGap.lean).
This is an explicit decoder at the information limit for this topology.
It assumes reliable votes and aggregation. The grouping and routing are
supplied, and the decoder does not restore individual links.

## How much can a row discard?

For odd q ≥ 3, every binary vote grid is possible within the guarantee.
Start with the grid majority as the collective bit. Flip just the AB link
of each dissenting triangle. This uses at most (q²−1)/2 errors.

Suppose a row must send one message before seeing the other votes.
Even if the receiver learns the exact total outside that row, the message
must distinguish all q+1 possible row counts. For two counts i < j, set
the outside total to (q²−1)/2 − i. Then i loses by one and j wins.
An encoder of raw rows also faces this bound by picking one representative
for each count. Reporting the count suffices. Thus three votes need two
bits, seven need three and 31 need five. No claim is made for interactive
aggregation or additional access to individual links.

[Lean](TriangleVote.lean) checks edge assignment, majority, the matching
upper limit, arbitrary vote flips and the exact one-message count budget.
The last theorem is for 2m+1 votes and a row of at most m+1 votes.
[Tests](test_triangle_vote.py) include all 20,854 patterns of at most four
errors on the nine-member graph at zero latent assignment for each sign.

Run `sh atlas/check-triangle-vote.sh` and
`sh atlas/check-tests.sh -p test_triangle_vote.py`.
