# When a collective relationship can control many operations

Take n cells in a nontrivial finite abelian group. A prepared, blank
register learns their sum. That symbol selects a reversible operation
on the cells, which may change them all. Suppose each selected operation
preserves the sum on the configurations for which it is selected.

One read of the sum then gives the same trajectory as recomputing it
before every operation, for any finite number of operations. A minimal
register can be returned to blank by reading the final cells even if
none of the original cell values survives. For example, rotate a ring
and add the sum to one cell while subtracting it from another.

## Why exact cleanup is possible

Loading and clearing each use a fixed sequence of probes. Each probe
reads one cell and permutes the register according to that cell. Paths
are read-only during these two scans. The machine must decode the sum
correctly and clear on every unchanged population. There is no other
input to cleanup. Feedback between scans can act on the population
without modifying the loaded symbol.

Every cell must be probed at least once in each scan. Otherwise changing
the omitted cell would require either two answers from one register
state or a permutation sending two distinct states to blank. Adding
each cell to the register on the way in and subtracting each on the
way out achieves both bounds. Its residual is old sum minus new sum.

For any such machine, clearing against a new population succeeds exactly
when both populations load the same register state. A register with
one state per group element is forced to encode the sum bijectively.
An oversized register might also remember an individual cell. Then
the sum alone can be insufficient. Equal sums at the endpoints allow
cleanup but do not guarantee correct decisions in between. The reuse
theorem requires invariance at every decision.

## What is saved

Compare k positive uses with compulsory blanking between uses to one
load and one final cleanup. The minimum scan counts are 2nk and 2n.
For 100 binary cells and 1,000 uses this gives 200,000 versus 200 probes.
Both perform the same 1,000 controlled operations. This counts scans in
the stated interface. A hardwired rule for a known sum needs no scan.

If each probe costs c and the extra holding cost per use is h, retention
wins precisely when k h < 2n(k−1)c, assuming other costs cancel. This
is conditional accounting. Reversibility supplies no positive value of c.

## Why reuse need not deplete the collective resource

The feedback is a permutation. The [exchange ensemble](RECORD_EXCHANGE.md)
is uniform within each sum class, so every one-time population statistic
is unchanged after any number of steps. Its free energy at a fixed
Hamiltonian is therefore unchanged as well. Individual trajectories
and correlations across time may change. This gives no repeated work
extraction. It supplies a way for one stable relationship to guide
dynamics without consuming it. The apparatus, storage lifetime, errors
and the origin of the invariant remain outside the model.

[Lean](RecordReuse.lean) · [Axiom check](check-record-reuse.sh) · [Tests](test_record_reuse.py)
