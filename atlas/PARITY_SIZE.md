# What a stable parity costs in reversible memory

In the [thermal reader](TRANSITION_HEAT.md), increasing correlation order
left the mean bath energy change fixed. Was the growing memory necessary?
For the following worst-case requirement the answer is yes.

Use a finite nonempty hardware state space S including the bath. The same
permutations P₀ and P₁ and the same binary readout operate at every
step. After observing a and updating to Pₐ(s), the reader uses this
state and the next bit b to guess a XOR b. Score the XOR of the guess
with the correct answer. The n errors are recorded here for analysis
only. No such archive is supplied to the reader.

Suppose the XOR of all n errors depends only on the starting hardware
state, for every starting state, every input word and either terminal
bit. There is no specified readout for the initial state. Its label
can be any function of that state.

## Exact constraint

[Lean](ParitySize.lean) proves all of the following.

* Fixing the initial hardware fixes every error individually. The input
  can change the answers, yet it cannot change which answers are wrong.
* Each possible error word comes from exactly |S| / 2ⁿ starting states.
  Hence 2ⁿ divides |S|. The thermal parity device attains 2ⁿ for n ≥ 1.
* At this minimum the error word identifies the entire initial state.
  With independent fair input bits and fixed terminal bit, the final
  hardware is uniform and independent of the error word, for every
  initial hardware distribution.

For 100 transitions and a two-state bath, a product state space therefore
needs at least 99 other binary memory cells. Those cells may start fair.
The bound counts available states and says nothing about the price of
preparing 99 clean bits.

## Proof idea

Changing just the terminal bit affects only the last error. The last
hardware state can be arbitrary by reversibility. Thus the guess must
have the form b XOR g(state). Each error then depends only on the
arriving sample and hardware, independently of the next sample.

Prepend a zero to any shorter stream. Undo its permutation to choose
the required starting state. The extra error is fixed, so parity is
stable at the shorter length as well. Induction fixes every prefix
parity and hence every individual error.

For one fixed terminal bit, [transition recovery](TRANSITION_ERRORS.md)
gives a bijection from input word and starting state to error word and
final state. Fix an error word e. If c starting states produce e,
there are 2ⁿc input pairs and exactly |S| output pairs. At equality
|S| = 2ⁿ, each starting state therefore maps the uniform input word
bijectively to final hardware. No thermal assumptions enter this proof.

## Thermal consequence

In minimum hardware with n−1 fair memory bits and an independent thermal
bit of excitation probability u, every such reader must finish with a
fair bath. For fixed energy gap Δ the mean bath energy gain is therefore
(1/2 − u)Δ. If the starting label is the bath bit, the probability of
each error word is its parity's initial probability divided by 2ⁿ⁻¹.
This gives the same hidden collective bias and the same bath energy
change as the explicit construction. These are paper consequences of
the counting and uniformity theorems. The proof assumes the mechanism
is already present. It supplies no cost for building or driving it.

## What breaks the argument

Tests enumerate every two-step reader with one through four states.
Of the 147,456 labelled four-state readers, 96 satisfy the requirement.
If the terminal bit is always zero, 960 satisfy the restricted parity
condition, and in 864 of these the error word varies with the input
for some fixed starting state. Those counts refute extending the
individual-error conclusion to one terminal bit. They leave open the
general size bound in that weaker model. Likewise a statistical parity
bias alone does not imply the worst-case hypothesis.

Run atlas/check-parity-size.sh and python3 -B -m unittest atlas.test_parity_size.

[Fixed endpoint follow-up](PARITY_BOUNDARY.md) resolves the whole-bit
cost for even lengths when the final observation is zero. The earlier
count for both possible terminal observations still applies as stated.
