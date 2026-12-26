# When a record outruns its source

Can one event recruit more and more of a reversible substrate until
nobody at the source can undo it? In this model the answer depends on
where the intervention can act.

**Once a signal has left, even replacing everything behind its leading
edge at every step cannot stop the edge.** A global inverse still
exists. The same law also admits a contracting solution. The distinction
is between what the equations permit and what an observer with limited
reach can reverse.

## A local reversible law

Give every vertex of an infinite tree four neighbours. Call one vertex
the root to specify the preparation. The update treats every vertex
alike. There is no test for depth, root or age in the law.

Each vertex holds two bits. Write a and b for the two fields and N(b)
for the parity of b on the four neighbours at each vertex. Then

    F(a,b)      = (b, a XOR N(b))
    F⁻¹(a,b)    = (b XOR N(a), a).

Swapping the fields exchanges the forward and inverse rules. We can
also state the constraint without choosing one temporal orientation.
For each triple of consecutive layers, the XOR of the two outside
layers equals the neighbour parity of the middle one. This still
supplies adjacency of layers. It does not derive change from nothing.

Put a mark at the root in both fields, with every other bit blank. Let
B(n) be the indicators of all sites at graph distance at most n from
the root. At distance n ≥ 1 from this preparation the forward pair is
(B(n−1),B(n)) and the backward pair is (B(n),B(n−1)). A vertex in the
interior sees four marked neighbours, which cancel. On the boundary
and just outside, one inward neighbour supplies the change. No new
commands or scheduled writes are supplied.

A site is visibly marked if either field is marked. In both directions
the visible record is B(n).

| Steps from the seed | Visible sites | Newly marked sites |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 5 | 4 |
| 2 | 17 | 12 |
| 3 | 53 | 36 |
| 4 | 161 | 108 |
| 10 | 118,097 | 78,732 |

The exact count is 2·3ⁿ−1. Growth is exponential because the tree has
three outward neighbours per non-root vertex. The tree and its
infinite supply of initially ordered sites are assumptions. The count
is spatial redundancy of one mark. It is no count of independent bits,
thermodynamic entropy or energy.

## What becomes irreversible for a restricted observer?

* **One step of rollback.** Restoring the visible record at n from the
  record at n+1 requires affecting every one of the 4·3ⁿ sites of
  the new ring. This is a support bound. It assigns no energy price
  and does not rule out operating on all those sites in parallel.
* **Repeated pursuit.** Start at the seed. After transition n+1 allow
  arbitrary changes to both fields at every site of depth less than
  n+1. All sites of depth at least n+1 must keep the result of the
  local law. On that exterior the disturbed and undisturbed histories
  agree exactly. A site there depends only on sites of depth at least
  n one step earlier. Induction gives the result even if the interior
  is wiped after every update. The newest ring remains marked, all
  sites beyond it are blank, and its radius is a clock.
* **Local loss of age information.** In the undisturbed history any
  fixed finite window eventually agrees exactly with the all-one
  fixed point on both fields. Even a perfect observer confined to
  that window cannot read the global age from late snapshots. The
  frontier carries that distinction away.

These statements concern the specified interventions. Someone able
to alter the leading edge or prepare barriers ahead has different
powers. The rule has no literal topological knot or conserved knot
invariant.

## Why there are two arrows

The inclusion B(n) ⊆ B(k) holds exactly when n ≤ k. The observed
record therefore gives an ordering away from the minimum. It cannot
select one global orientation. At the same nonzero radius the two
underlying states have identical visible records but under F one grows
and the other shrinks. In this example the projection even fails to
determine the next visible state.

There is a more basic obstruction. If a reversible law F has a reversal
R with R F R = F⁻¹, the preparation is fixed by R and the observation
ignores R, then the records at +n and −n coincide. The two fields
supply an explicit R here. A unique sign would have to come from
somewhere else. A local observer who calls increasing record extent
the future could use opposite orientations on the two branches.

## How special is the preparation?

All-zero and all-one configurations are fixed. Injectivity precludes
a distinct history passing through either fixed point and then leaving
it. The seed was supplied. The expanding solution cannot explain the
origin of its own preparation.

Linearity lets us flip the root in both layers of **any** background.
The difference between the two runs is exactly the expanding pair.
A difference in a matched experiment need not be readable from one
run. For example, after one step an unrelated fair neighbour can mask
the root bit at a site. Two adjacent marks on otherwise blank layers
cancel throughout the overlap of their expanding balls. The source
itself goes dark even as the outer differences keep spreading.

This is the next physical issue. Under what interaction and boundary
conditions would a record repair itself in an occupied substrate,
rather than being erased by other signals? A theory of a cosmological
arrow would also have to account for the initial order and the law's
effective locality. This example assumes both.

## Relation to existing work and checks

The two branches invite comparison with the two directions of
increasing shape complexity in the gravitational model of
[Barbour, Koslowski and Mercati](https://doi.org/10.1103/PhysRevLett.113.181101).
The role of many accessible copies has a separate analogy in
[quantum Darwinism](https://arxiv.org/abs/quant-ph/0308163).
This construction is classical. Neither gravity nor quantum
measurement is present in the rule. No priority claim.

[Lean](RecordKnot.lean) and its [audit](check-record-knot.sh) cover
reversal, both exact profiles and counts, the clock and orientation
ambiguity, interventions, superposition and local convergence.
[Finite-support code](record_knot.py) and [tests](test_record_knot.py)
check both directions, interference and one-step masking. See also
[the cost of an internal reference](REFERENCE_SCHEDULE.md) for the
different question of how a reader processes a series of observations.

[The recovery deadline](KNOT_RECOVERY.md) solves the single-run
readout question for an unknown matched background. With both
channels available out to radius r, the last possible starting step
for guaranteed recovery is r+1, even with unlimited future observation.
