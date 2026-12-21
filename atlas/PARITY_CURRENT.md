# One collective bit preserves a current that every proper subset misses

Extend [HiddenCurrent](HIDDEN_CURRENT.md) by replacing each transition
route with n binary labels, n ≥ 1. Given the route, sample uniformly from
words whose parity equals the route. Use fresh labels every transition.
The state before and after the transition remains visible. Reversal
preserves the whole word. The parity rule is built into this classical
model. It is a possible observation mechanism, not a proposed microscopic
law for helium.

Flipping any single label exchanges the two route classes. Thus a score
that ignores even one coordinate has the same conditional mean as on a
uniform word. This includes indicators of every partial reading. The
result applies separately to each visible transition. Multiplication along
a fixed transcript proves equality of all finite transcript probabilities
across drives. The skipped coordinate can change at every step. For an
adaptive reader each leaf fixes the questions asked, so a leaf that
leaves any coordinate unread has an indicator invariant under its flip.
One cannot combine different subsets of the *same* transition to cover
all coordinates and still claim this guarantee.

The resolved entropy production sums (F−R) log(F/R) over all words,
using the stationary forward and reverse weights. Each route's two
weights are divided by the same multiplicity. The log ratio survives
and the multiplicity cancels in the sum. Recording only parity together
with state transitions preserves this full value. At zero drive it is
zero. At unrestricted drive it has no finite upper bound even for fixed n.
A physical reading requires the reservoir assumptions in HiddenCurrent.

For example, with 100 labels, 99 raw bits per transition can never
distinguish the two drives. One parity bit per transition retains the
entire stationary entropy production. This is a statement about the
law inferred over repetitions. A single sample does not estimate a rate.
Computing parity requires access to all labels or a coupled detector.
The result makes no claim about the energetic cost of that computation.
The underlying model still has just two relevant route classes, so
high observation order alone says little about dynamical complexity.

Run atlas/check-parity-current.sh for the ten Lean results and axiom
audit. Theorems observe and allTimes address partial observations.
Theorems recover and sufficient give the exact compression.
