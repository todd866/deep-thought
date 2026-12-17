# When a predictable run can end

Fix a deterministic update and the same binary reader at every step. A history is the first k outputs. Prediction here means agreement across every initial state compatible with that history. A successful guess on one trajectory is insufficient.

## Two routes to permanent prediction

If every attainable length-k history determines the next bit, each such history determines the entire output stream. Append the agreed bit, drop the oldest bit, and apply the same rule to the shifted pair of states.

A stronger conclusion holds if states admit a binary operation preserved by the update and the observation takes this operation to XOR. **One** attainable history that determines the next bit suffices. Given its representative x and any two states y,z with matching prefixes, combine x with the combination of y and z. This gives the prefix of x again. Its next bit must agree with that of x, cancelling the contribution of y and z. Hence every pair with matching prefixes agrees at the next step, and the first result applies.

Neither argument needs an inverse or a dimension bound. Only the observable stream is determined. Hidden states can remain different. The first result also requires a common rule across histories, so a restriction to a selected initial ensemble must be preserved under the update to reapply it.

## A reversible counterexample

Move one step right on the integers. The reader flashes only at 0 and k+1. An initial flash guarantees the following k outputs are zero. The next output is one from the first location and zero from the second. The update has an inverse. The reader breaks XOR structure. This is a family indexed by k, with no probabilistic assumptions.

The finite cyclic word consisting of a one, k zeros, another one and k+1 zeros has the same effect. In either example two compatible starting locations suffice. A late surprise alone gives no lower bound growing with k on the number of hidden possibilities compatible with the initial flash.

## Verification

[Lean](DelayLaw.lean) proves the two implications, inverse identities and the integer example for every natural k. The [experiment](delay_law.py) pulls a sensor mask back along the linear dynamics and uses the [signed query checker](TRIANGLE_LEARNING.md#three-outcomes-for-one-loop). In dimension n the first linearly dependent observation occurs by index n because there are only n independent masks. A cyclic shift observed at one coordinate attains this bound.

[Tests](test_delay_law.py) compare all 168 invertible three-bit linear maps and seven nonzero sensors with direct enumeration, including seven output positions starting at the prediction threshold. They also check finite cycles. A delayed loss of determinacy rules out the combined assumptions of the XOR model. It cannot identify which assumption failed. The step index is supplied here, so the construction does not derive physical time.

## Total states versus compatible starts

If every flash is followed by k quiet steps in a finite reversible system, write F for the number of flash states and M for those that still show no flash at step k+1. Then the total number of states is at least (k+1)F + M. Count slots 0 through k from each flash, plus slot k+1 for each miss. A collision would cancel the common number of steps by injectivity and put a flash inside a forbidden interval.

Two compatible starts with opposite return outcomes therefore require at least 2k+3 states overall. The cyclic example above attains equality. More generally use F consecutive gaps around one circle, M of length k+2 and the rest of length k+1. Extra states lie either in longer gaps or in cycles without flashes. Without injectivity, two trajectories can merge and the bound fails.

[Lean](FlashPacking.lean) checks both lower bounds. The [cycle audit](flash_packing.py) and [tests](test_flash_packing.py) check the decomposition, sharp family and non-injective counterexample. A state count does not determine geometric dimension.
