# A one-symbol record can organise a whole population

Start with n independent fair bits and a register prepared at zero.
Exchange the register with the parity of the population. The population
then has even parity with certainty. Every strict subset retains its
original joint distribution. The register now holds the old parity,
an independent fair bit. Run the same operation again to undo it.

For 100 cells, 2⁹⁹ configurations remain possible. The single constraint
has removed one bit of uncertainty from the cells while adding one bit
to the register. The number of cells involved in a correlation and the
amount of information it carries can differ enormously.

## What feeds back

For any finite abelian group G, write S for the sum of the cells and a
for the initial register. Change a chosen cell by a−S and put S in the
register. Each correction is a reversible translation once S is known.
The joint operation is its own inverse. If a equals zero in the binary
example, the recorded parity determines whether the chosen cell flips.

In any scheme that records a symbol and selects a population permutation
from that symbol to force the target sum for every input, at least |G|
symbols are necessary. Each branch can send at most one target class
worth of inputs into that class. The Lean proof gives an explicit
bijection between all inputs and the product of a symbol and a target
configuration. Sum feedback attains the bound.

A local implementation subtracts every other cell from the register,
swaps it with the chosen cell, then adds those other cells back to the
register. That uses 2n−1 reversible pair operations. This implementation
is checked in finite examples. Its gate count is an upper bound. A
single symbol of memory does not make all those interactions free.

## Thermodynamic accounting

Let C(p) draw a sum according to p and then choose uniformly within the
corresponding class. For independent inputs the exact law is

    register p × cells C(q)  →  register q × cells C(p).

For any probability law p, every observable omitting one cell has the
same expectation under C(p) as under independent uniform cells. With
equal configuration energies, the excess free energy of C(p) over
uniform cells equals that of p over a uniform register, namely
kBT times the relative entropy of p from uniform in nats. This also
covers noisy preparation. A definite binary register transfers kBT ln 2
to an initially uniform population. A uniform register transfers zero.

This models reversible redistribution. It does not derive the first
irreversible registration, heat dissipation, persistence under noise,
or a net work saving over repeated cycles. To preserve the correlation
while reusing the register one must account for its preparation again.
The next question is whether a retained relationship changes subsequent
interactions enough to offset preparation, coupling and maintenance.

[Lean](RecordExchange.lean) · [Checker](check-record-exchange.sh) · [Finite checks](test_record_exchange.py) · [Earlier encoding](COLLECTIVE_RECORD.md)
