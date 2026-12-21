# What a controller has to supply for a lasting write

The [previous comparison](RECORD_BLANK.md) optimised over devices and
specified the distribution *after* preparation. Here we include a
preparation channel on a fixed device. For a fair bit held for 1024
steps the informed device has three distinct numbers.

| Quantity | Bits |
| --- | ---: |
| Prepared device alone, using match information | 6 |
| Minimum independent input preparation on this device with equilibrium-preserving control | 11 |
| Remaining divergence in the auxiliary memory conditional on the prepared device, in the swap below | 5 |

All entries use relative entropy from uniform equilibrium. The last
two parts of the full output budget are 6 + 5 = 11. No heat dissipation
is implied. The earlier 10.0014-bit independent optimum used another
device. This distinction matters when comparing physical implementations.

## General bound

Let F be a permutation of finite states preserving a positive reference
law Q and the source R. Let C be the reader, M the states where C = R,
and Q(M) = 1/m for m > 1. Write S for the support of the initial law P.
Require Q(M given S) = 1/m. A separately prepared hidden variable under
a product reference meets this condition.

A controller K may use all state variables and randomness. From any
supported input, every possible output must preserve the original match
status and give a correct readout under F at every step 1 through L.
For a literal copy task also preserve the source itself. The lower bound
already holds under the weaker match condition. Suppose QK ≤ bQ pointwise.
Here b measures the maximum concentration allowed when applying K to Q.
It equals one for an equilibrium-preserving controller, including every
permutation on a uniform state space. It is not a work measurement.

Let A and B denote successful starts after the controller, respectively
matching and mismatching at that moment. Then

    Q(S ∩ M) ≤ b Q(A),       Q(S outside M) ≤ b Q(B).

Sum the incoming reference weights of all supported starts in each class.
Each unit must land in its corresponding successful class. Combining
these inequalities with Q(A) + L Q(B) ≤ 1/m gives

    D₂(P ‖ Q) + log₂ b ≥ log₂(1 + (m−1)L).

On a particular device the second inequality alone gives the stronger
bound log₂((m−1)/(m Q(B))) when Q(B) is sufficiently small. When Q(B)
vanishes the task is impossible. The proof uses exact success, so a
small failure probability needs separate analysis.

## Same device and a reversible implementation

Take the informed device in [RecordBlank](RECORD_BLANK.md). For each
source and initial reading there are mL hidden indices j. Each wrong
pair admits just one successful index, zero. Thus Q(B) = (m−1)/(m²L)
and the device bound is log₂(mL). With b = 1, starting at j = 0
independently and doing nothing achieves it.

Now choose an integer b between 1 and L. Start j uniformly in 0,…,b−1
and give the controller a separate b-state register a initially zero.
If the pair disagrees and j < b, swap j and a. Otherwise do nothing.
The condition survives the swap so the full operation is an involution.
Ignoring a gives a device channel with maximum concentration b, since
exactly b mismatching indices map to zero for a fixed wrong pair.
The input device divergence is log₂(mL/b). The clean auxiliary contributes
log₂ b. Together they saturate the bound.

At b = L the device marginal is exactly the earlier informed preparation.
On mismatches a contains the old uniform index. On matches it remains
zero. Its average conditional divergence from uniform is log₂ L / m.
For m = 2 and L = 1024 this is five bits. The controller retains a
resource correlated with the device. Recovering it while retaining the
readout would require an additional protocol.

[Lean](RecordControl.lean) proves the channel bounds and the permutation
case. The explicit swap and resource accounting are derived here and
checked by [enumeration](test_record_control.py), including all auxiliary
sizes for selected small devices and prepared starts up to L = 1024.

Run `atlas/check-record-control.sh` and `python3 -B -m unittest atlas/test_record_control.py`.
