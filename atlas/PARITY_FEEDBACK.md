# The value of retaining one decision

Take two independent three-bit [parity blocks](PARITY_LEDGER.md) at noise
1/5. Each has fair independent P,Y, noisy parity Z and decision D = P AND Y.
Require exact answers for all inputs. Start blank, read D at each boundary
and reset all remaining state at the end. Only the current symbol is free
side information during an update. Output reading and the fixed schedule
are unpriced. Put H = h(1/4) = 0.811278... bits.

| Boundary rule | Minimum total bits |
|---|---:|
| No memory | 2(H + 1/2) = 2.622556... |
| Retain any deterministic state independent of the first decision | 2.622556... |
| Keep exactly the first decision as the boundary state | 2.524888... |

The third row changes the reset contract. It permits one decision to
persist until the next block. It does not solve the general learning
problem with persistent memory. The second row makes independence an
explicit restriction, stronger than simply forbidding an exact copy.

## A controller attaining the third row

On the first block store P, replace it by D at Y and keep T = 1−D at Z.
This costs 1/2 before final erasure. On the next block keep (T,P), then
(D,A) with A = P for Y = 0 and A = T(1−P) otherwise. Replace (D,A) with
1−D at Z. The answer never depends on the previous decision. The partition
of rejecting inputs does. Only P = 0, Y = 1 preserves T at the middle step.

This costs 3H/4 at Y and H(A | D,Z) at Z, totalling 1.213609962... bits
before the final H reset. Repeating the rule costs this amount per further
block since T has the same law and is independent of each fresh block.
The saving is 0.097668... bits per further block, including the difference
in reset schedules. No random source is supplied. This is a local Shannon
ledger, without a claim about physical heat.

## Finite optimality certificate

For the final block let T be the incoming memory. We may retain (T,P)
until Y. Any earlier deterministic compression can be deferred to Y at
no greater charge. In detail, if R is the state after P, correctness
forces R to determine P. Its update costs H(T | R,P) = H(T | R).
Adding H(R | S,Y) for the next state S gives H(T,P | S,Y) by independence
of Y and the chain rule. At Z, keeping more than D before the final
reset cannot help, by the [single-block inequality](PARITY_LEDGER.md).

S must distinguish the accepting pair 11. Splitting that class by T
reduces the Y charge exactly as much as it increases the Z charge since
on 11, Y is fixed and Z is independent of T. This leaves six rejecting
inputs (00,01,10 each with two possible T values), hence 203 partitions.
For each, sum H(T,P | S,Y) and H(S | D,Z). With integer masses of total W
and table product M(X) = product of cell counts raised to their own counts,
the exponential of W times this sum in base two is exactly

    M(S,Y) M(D,Z) / [M(T,P,Y) M(S,Z)].

[Enumeration](parity_feedback.py) compares these ratios as fractions.
[Tests](test_parity_feedback.py) check the inequalities with integers
and cross-check every partition against an independent entropy ledger.

* Constant T gives minimum 1/2. Keeping the first decision costs at least
  1/2 on the first block by the same calculation. With weights (1,3) the
  displayed controller minimises the next charge, strictly below H + 1/2.
* For independent retained memory C, condition on the first decision being
  one. Then P = Y = 1, so only Z varies. By determinism and independence
  from D, C is constant or has weights (1,4) up to relabelling. In the
  latter case the next block alone costs strictly over one bit before its
  final H reset. The first decision reset costs H since C is independent.
  Even granting zero first-block update loss, this exceeds the blank
  strategy. Constant C recovers the blank optimum.

[Lean](ReversibleRead.lean) checks the controller's Boolean identities.
The optimality argument uses the chain rule and exact Python enumeration.
Longer blocks can supply more randomness even on acceptance. Arbitrary
correlated memory and longer streams are outside this certificate.

[Arbitrary memory bound](PARITY_ENVELOPE.md) proves optimality of decision reuse at a matching noise rate.
