# When can the record decide whether the substrate is reversible?

## An observational limit

Specify any deterministic update F(a,x) on a nonempty state type, including
a many-to-one reset. Store x at position zero of a two-sided tape. The
positive half is initially blank. For each input a, swap the blank symbol
and F(a,x) in slot one, then shift the tape one place to the left. The
old visible state is now at −1. To undo the update, shift back and apply
the same swap. The update is a bijection even away from the prepared
tapes. On prepared tapes it gives exactly the prescribed visible law.

The same implementation works for all finite input words, however long.
HiddenDynamics.noVerdict lets the observer use even the entire table
of these responses. No function of the table distinguishes the two
implementations. Extra interventions on hidden slots fall outside the
table. The construction permits arbitrary functions, including ones
for which there is no effective algorithm. It is a mathematical extension,
with no guarantee of locality, computability, efficiency or physical
realisation. The history construction has an important precedent in
[Bennett's reversible computation](https://www.dna.caltech.edu/courses/cs191/paperscs191/bennett1973.pdf).

## Where the physics enters

Take a relay with two thresholds. An excursion above the upper threshold
sets the output, an excursion below the lower clears it. Returning to the
dead band holds the last value. Each excursion starts at the same control
setting. At that setting opposite histories give different responses.
Demand exact behaviour for every sequence, including repeated sets or
clears. This is a discrete input-output model of hysteresis. Running an
inverse microscopic map is different from returning the drive to neutral.

Suppose a measurable prepared set B must work for all words of length n.
Both microscopic commands are invertible and preserve a common probability
measure μ. The two images of each reachable ensemble must be disjoint,
since their outputs differ. Both have the original measure. Consequently

    μ(reachable at n) = 2^n μ(B),   so μ(B) ≤ 2^(−n).

The proof uses inverse-update preimages and measure preservation. It
needs no bound on dimension. Unlimited exact overwriting forces a null
preparation under that measure. A null preparation can be nonempty.
A finite invariant measure alone gives no upper bound on lifetime unless
the allowed preparation has a positive lower bound on its measure.

For a finite state set the requirement is exactly 2^n states for n ≥ 1.
A reversible circular shift XORs the command into the outgoing oldest bit.
Starting from zeros the first n outputs are correct. At capacity, the 2^n
histories end in distinct states. For uniform histories, any subsequent
common injective operation leaves exactly half on each side of the readout.
This is an ensemble statement. A reset or feedback chosen using the actual
history changes the assumptions.

## Deep Thought's working boundary

The unrestricted reversible explanation can fit every deterministic
record and hence by itself predicts no distinctive observation. The
size of the allowed preparation, the set of admissible interventions
and preservation of volume constrain it. Negative log preparation
volume in bits must be at least n. Converting this number to heat
requires a thermodynamic model. Neither measurement collapse nor a
cosmological arrow of time follows. The construction also takes update
order as given. It does not derive that order from a clockless substrate.

An immediate discrimination test is to bound the prepared fraction
independently and test repeated writes from that entire set. A violation
would reject the joint assumptions. Finite samples alone do not certify
zero error on every history. A noise-tolerant bound and a justified
physical invariant measure are the next open problems.

Run atlas/check-hidden-dynamics.sh and atlas/check-reversible-relay.sh
for the nine and ten Lean results and their axiom audits.
