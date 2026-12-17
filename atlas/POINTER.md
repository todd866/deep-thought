# How much of a reversible state reaches a record?

## A clock-free example

Take a uniformly distributed N-bit word X and an independent mask M
with probability 0.49 of being one. Compare configurations by the
involution (X,M) ↦ (X,Y) where Y = parity(X) XOR M. Only Y is public.
Changing any one bit with M fixed reverses Y. Yet either reading is
compatible with every word. The joint state retains X exactly.

Y is fair. Conditional on X its entropy is the binary entropy h₂(0.49).
Thus the mutual information I(X;Y) = 1 − h₂(0.49) is about 0.000289
bits for every N ≥ 1. The word entropy is N bits. These are averages
under a stated probability law. A fair mask would make I zero even
though changing one input bit still changes the output at fixed mask.
No clock or signal speed occurs in the joint distribution. Neither
the word length nor its physical existence follows from the public law.

## A phase example

Consider two equally weighted interferometer paths correlated with pure
environment states on at least two qubits. Write 0 and 1 below for the
all-zero and all-one words. Let a,b be positive with a²+b²=1 and |z|=1.

    E₀ = a|0⟩ + b|1⟩,       E₁ = b|0⟩ + za|1⟩.

All proper environmental marginals conditioned on the path, and even
all joint computational-basis probabilities, are independent of z.
Tracing out any nonempty complement kills the off-diagonal term.
Yet the fringe visibility |⟨E₀,E₁⟩| = ab|1+z| ranges from 0 to 2ab.
A full product-X measurement on E₁ has expectation 2ab Re z and
determines squared visibility given a,b. Access to the interferometer
itself can also distinguish the alternatives. Compare [Englert's
visibility inequality](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.77.2154).
Nothing here implies an inaccessible phase carries energy out of the system.

## Energy accounting

For three sites on a cycle, adding the same signed transfer to each
edge leaves every net balance unchanged. Summing balances determines
total net export if the model includes every external exchange.
Internal circulation and escaping radiation are distinct. For example
[Birkhoff's theorem](https://arxiv.org/pdf/1304.3253) allows a pulsating
spherical body with a static vacuum exterior and no gravitational waves.

[Pointer.lean](Pointer.lean) verifies reversibility and compatibility,
the two-word marginal and visibility algebra, and the transfer identities
using the [shared ontology](ONTOLOGY.md). Entropy calculations and
physical interpretations are on paper.
