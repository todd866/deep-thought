# A sharp time cost for writing one collective relation

Place a register at site 0 and d cells at sites 1 through d, with d ≥ 1.
Each site holds a residue modulo n, n ≥ 2. Write the input register r
into the alternating sum C of the output cells, starting with a plus.
The register may finish in any state. The writer must be reversible.

**Exactly d neighbouring rounds suffice.** With independent uniform
input cells and any independent register law, even one round early the
output C is uniform conditional on r. The optimal writer makes C = r
with certainty at round d.

## A local construction

Swap the register and cell 1. Then visit each successive edge once from
left to right. Replace the pair (a,b) by (b,b−a). The inverse sends
(u,v) to (u−v,u). Each replacement extends the alternating sum of the
processed prefix by one site while preserving its value.

For three cells, the path is

    (r | a, b, c)
    (a | r, b, c)
    (a | b, b−r, c)
    (a | b, c, c−b+r)

The residual register holds a. This circuit rearranges the cells and
does not implement the specific involution in [RecordEvents](RECORD_EVENTS.md).
It implements the same output law for independent uniform cells. Indeed
the inverse recovers r = C, so the probability of each full output is
q(C)/n^d for input register distribution q. The residual register is
uniform and independent. The [free-energy calculation](RecordBudget.lean)
therefore applies unchanged. Equal shifts on adjacent cells preserve
the final sum. No protection during the write is assumed.

## Why the deadline is sharp

Run the writer backwards. After t rounds the reconstructed input register
can only depend on output sites 0 through t. For t < d, varying the last
output cell leaves that register unchanged and cycles C through every
possible value exactly once. Every value remains possible even for one
fixed target. On a finite line with uniform input cells, these alternatives
have equal probability because the circuit permutes configurations.
Grouping by all outputs except the last gives chance success 1/n at every
earlier round. For a known target the circuit still must be a permutation
on the full state space with no other fixed workspace.

[Lean](RecordSweep.lean) uses a half-line with arbitrary tail. Locality
requires that the first k+1 output sites depend only on the first k+2
input sites in both directions for each round. This includes disjoint
nearest-neighbour gates. The lower bound uses only the inverse condition.
A finite chain circuit extends by the identity. The theorem noBias proves
the equal-weight identity separately for each fixed complement of the
last site. The finite probability statement follows by summing those
identities. No uniform counting law on infinite configurations is needed.

The depth counts sequential dependencies. The order of gates is supplied.
The construction assumes no extra clean workspace and imposes no energy
or physical duration per gate. Deriving autonomous scheduling or a bound
on dissipated work needs further assumptions.

Run `atlas/check-record-sweep.sh` and `python3 -B -m unittest atlas/test_record_sweep.py`.
