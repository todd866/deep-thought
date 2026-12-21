# How one record controls a collective relation

Take n independent fair bits, n ≥ 2. Prepare a separate bit r. Leave the
first n−1 bits u alone. Write q for their parity and b for the last bit.
Apply the following reversible exchange.

    (u, b, r) ↦ (u, q XOR r, q XOR b).

The old register sets the new collective parity. The register receives
the old collective parity. Applying the map twice recovers everything.
The Lean proof works for any Boolean summary q of u. Parity gives the
extra property of invisibility to every proper subset.

For fixed r each admissible output string has two equally likely input
strings, one per outgoing register value. Omitting any one output bit
leaves exactly one completion to parity r. Thus every proper subset is
uniform. Joint entropy falls from n to n−1 bits, with all single-bit
entropies unchanged. Total correlation is exactly one bit. The outgoing
register is independent and fair. With an independent noisy register of
entropy h bits, the same counting gives n−1+h bits of joint entropy and
1−h bits of total correlation. Record reliability transfers to collective
organisation exactly in this model.

This saturates a simple bound. For uniform X and an independent binary R,
any permutation producing Y,S preserves H(Y,S) = n+H(R). Hence
H(Y) ≥ n+H(R)−1 and total correlation of Y is at most 1−H(R).
If S must stay fixed for a fixed input register, the induced map on X is
a permutation. It cannot force a parity. Lean proves the surjectivity
obstruction and the exchange identities. Entropy statements here are
paper derivations. The Python test checks small uniform examples.

A record can also be reused as a control without being overwritten when
other resources are available. For example a controlled flip on a system
already constrained to even parity can select either parity. Starting
with uniform unconstrained bits makes that same flip ineffective.

With degenerate energies at temperature T, the free energy relative to
uniformity is k_B T ln(2) times the entropy deficit in bits, directly
from F = U − TS. Here the register loses exactly the free energy the
system gains. The permutation itself needs no logical erasure. This says
nothing about interaction time, locality, dissipation in hardware or the
cost of evaluating q. A one-bit interface still requires collective access.

## How long can a reversible system supply fresh directional evidence?

Following [the hidden order statistic](ORDER_ARROW.md), let F permute a
finite space with stationary full-support probability P. Let J reverse
the dynamics (F J F = J) and complement a Boolean observable. Reversing
a length m trajectory by J F^(m−1) exchanges all-true and all-false
histories. Stationarity gives the reversed starting weight P(Jx).
Therefore the all-true probability is at most K times the all-false
probability for any K bounding P(x)/P(Jx) everywhere.

Suppose true has probability at least p > 1/2, p < 1, initially and
after either constant history through length m−1 whenever defined.
The two extreme probabilities are bounded below by p^m and above by
(1−p)^m respectively. Thus K ≥ (p/(1−p))^m. Full support makes K
finite, so this guarantee cannot persist forever. Lean formalises this
using probability inequalities without division by a history mass.

Sharp example on paper: rotate m independent Bernoulli(p) bits on a ring.
Read position zero. J reflects indices about zero and complements bits.
The first m reads are independent and K equals the bound. The next read
repeats the first. The Python test enumerates these paths on small rings.
K measures directional bias, with no assumed conversion to energy.
The feedback exchange and this stationary bound have separate hypotheses.
