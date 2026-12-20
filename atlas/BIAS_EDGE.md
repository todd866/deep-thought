# When two early readings beat a stronger late one

Suppose one move and one reading cost the same. A reading is a binary
sign correct with probability (1+s)/2 under either state. Two actions
can buy two independent readings at bias s, or a move to bias S and
one reading there. Assume 0 ≤ s ≤ 1 and 0 < S ≤ 1.

**One late reading can reproduce the full pair of early signs exactly
in distribution under either state if and only if**

    S ≥ 2s/(1+s²).

The reconstruction uses fresh randomness independent of the hidden
state. It reproduces the joint distribution, including disagreements.
It cannot retrieve the particular signs that would have occurred.

## A rare event changes the answer

Let the prior probability of true be 1/8. Each early reading is 75%
accurate. The late reading is 87.5% accurate, below the required 90%
threshold for reproducing the pair.

| Two-action strategy | Overall accuracy |
|---|---:|
| Move and optimally decode one late sign | 56/64 = 87.5% |
| Read twice and declare true only on two positives | 57/64 = 89.0625% |

Two positives are nine times as likely under true as under false.
A single late positive has a likelihood ratio of seven, just enough
to balance the seven-to-one prior odds. Under equal priors the order
reverses. The late sign gives 87.5%, while two early signs with ties
broken fairly give 75%.

## A test for any finite observation

For any finite output alphabet, let P and Q be the output distributions
under true and false. [Lean](BiasEdge.lean) proves the exact decoder
criterion for each output x, in both directions.

    (1−S) P(x) ≤ (1+S) Q(x)
    (1−S) Q(x) ≤ (1+S) P(x)

The two decoder rows come from inverting the two-by-two sign channel.
The inequalities make every entry nonnegative and normalisation makes
each row sum to one.

For t independent early signs it suffices to test the all-positive word.

    (1−S) ((1+s)/2)^t ≤ (1+S) ((1−s)/2)^t

Whenever this fails, at prior (1−S)/2 the all-positive rule strictly
beats every decoder of one late sign. The [complete tree](FULL_DEPTH.md)
has next-level bias greater than twice the current bias, so its adjacent
levels pass the two-read test. The counterexample changes the bias
profile. These are statistical comparisons under specified noise laws.

Run `sh atlas/check-bias-edge.sh` and
`sh atlas/check-tests.sh -p test_bias_edge.py`.
