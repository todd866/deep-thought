# When does a reversible system remember its control bit?

Extend [the parity exchange](ARROW_SUPPLY.md) to **every permutation**
of a uniform finite system of size N and an independent binary register R.
Keep only the output system Y. Calibrate the best decoder of the old
register from Y by testing all 2N inputs equally. Call its error rate e.
Then for any actual register bias, in bits,

    log₂ N − H(Y) = (1 − 2e) (1 − H(R)).

The calibration distribution matters. Always guessing the common input
can give very low error under a strong bias while transferring nothing.

## Why it holds

Each y has two preimages, one for each possible outgoing register value.
If the incoming labels disagree, y has uniform probability 1/N and any
decoder misses one of the two test cases. Otherwise the label is recoverable
and the probability is twice that label's input probability divided by N.
Summing gives the identity. Thus for a nonzero entropy deficit, full
transfer is equivalent to perfect recoverability from Y alone.

[Lean](RecordTransfer.lean) uses natural logs. The density is N times
the output probability. Theorems best and fraction give the minimum
error count and normalised identity, and optimal gives the equality case.
Dividing by ln 2 changes units. At equal energies multiplying the bit
deficit by k_B T ln 2 gives the marginal free energy above uniform.
This identity does not estimate the cost of implementing a permutation.

## When the order is entirely collective

For n bits the deficit splits into total correlation and the sum of the
individual bit deficits. A swap into one visible bit and a parity exchange
both attain full transfer. Only the latter hides it from each proper subset.

A stronger consequence follows on paper. Suppose the input register is
biased and every (n−1)-bit output marginal is uniform. Write w(x) for
the output density minus one. Marginal uniformity says w changes sign
across every edge of the binary cube. Walking from zero to x gives

    w(x) = w(0) (−1)^(number of ones in x).

Each density is one of 2p, 1, 2(1−p) for p = Pr(R=1). Hence either
all densities are one, or every output decodes the register by parity
up to a global flip. Partial transfer with perfect concealment is
impossible in this model. Additional discarded degrees of freedom or
randomised dynamics can invalidate the two-preimage argument.

Run atlas/check-record-transfer.sh and python3 -B atlas/test_record_transfer.py.
The latter checks all 40,320 three-bit permutations at four biases and
enumerates hidden density patterns for two and three output bits.
