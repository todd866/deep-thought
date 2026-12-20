# The last label matters

Consider the [temporal relay](TEMPORAL.md) at n positive sites over two
rounds. Each site takes two five-valued input coordinates and emits one
of eight public labels per round. Compare retention with reset from the
same fixed, nonzero hidden state.

* Every proper subset of the 4n input coordinates is independent and
  uniform. Each complete input tuple also has positive probability.
* Every proper subset of the 2n public labels has exactly the same
  distribution under retention and reset.
* The full joint distributions differ. In fact, for any deterministic
  update law F the exact distribution identifies the starting state s
  and the transition row y ↦ F(s,y).

The second claim concerns these two laws and more generally updates that
ignore the first public response. For arbitrary feedback, losing any
second-round label still cancels the signal. Losing a first-round label
can have a different effect because that label can control the update.

## Construction

Take a = (1, −2, −2, 1, 2) and b = (0, −2, 1, 2, −1). For a vector x of
n input pairs let M(x) be the product of a[row] b[column] over all sites.
For the two inputs x and z, assign the integer weight

    W(x,z) = B + M(x) M(z),    B = 16^n + 1 + c

with c any nonnegative integer. Divide by B × 25^(2n) to get probabilities.
Both vectors sum to zero, so summing over any one scalar leaves only
the constant term. The chosen weights are a witness, with no claim of
optimality.

The [selector](SELECTOR.md) turns one pair into a tag. Summing the signed
weights in the preimage of each tag yields the following exact table.

| State | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 4 | −6 | −2 | 5 | −3 | −5 | 6 |
| 1 | 1 | 4 | −6 | −2 | 7 | −3 | −5 | 4 |
| 2 | 1 | 4 | −6 | −2 | 7 | −3 | −4 | 3 |

Let D(s,y) multiply these entries across sites. The weight of an output
pair (y,w) differs from the independent-input baseline by exactly

    D(s,y) D(F(s,y),w).

Each row sums to zero. Every entry is nonzero. The all-zero label vector
has product one for every state. Replacing a single zero by seven reads
that site's trit through the distinct values 6, 4 and 3. These facts give
both the cancellation and the reconstruction.

## Finite check and limits

At two sites starting from (1,2), with c = 0, the record (0,0) then (7,0)
has weight two less under retention than under reset. The test enumerates
390,625 input tuples and checks that dropping any of the four labels
eliminates every discrepancy. A single record does not identify the law.
The theorem uses exact distributions across repetitions with a fixed
start. It gives no practical sample bound or evidence of a biological
mechanism.

[Lean](HighOrder.lean) proves the identities at arbitrary size. The
[tests](test_slip_order.py) include all 19,683 single-site combinations
of initial state and transition row. Run `sh atlas/check-high-order.sh`
and `sh atlas/check-tests.sh -p '*slip*.py'`.
