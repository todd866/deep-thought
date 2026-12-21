# When feedback cannot locate hidden structure

Start with the [two-route experiment](SLIP_JUNCTION.md). Give an observer
the full endpoint phase at every update. Permit it to set the next source
input using the entire observed history, including the current reading.
The timing pattern is fixed. The downstream phases are prepared identically
in the neutral set {2,5,9,12}.

Two layouts give identical endpoint records under every deterministic
policy exactly when their total disagreement counts coincide. Arbitrary
memory, waiting before probing, and changing the input after every
measurement are all included. A policy with independent random coins can
be compared by fixing the same coins in each experiment.

The proof all_inputs in SlipJunction removes the old restriction on the
initial source for the equal-count direction. A nonneutral initial source
still suffices to distinguish unequal totals. The response at time t only
uses earlier source inputs. In [SlipFeedback](SlipFeedback.lean), iterating
the response and controller together settles each finite prefix, giving
existence and uniqueness of the closed-loop trace. Classification follows
by substituting the equal response functions. The controller itself need
not be reversible.

## One internal change per trial breaks the equivalence

Use m timing boundaries, distance D = 3m+1, and a common starting phase
for the first clock. Let F(r) count disagreements through boundary r.
A baseline trial with nonneutral source gives the first nonneutral
endpoint reading at B = D + F(m).

On a fresh trial, set just rotor j to phase zero, numbering the first
rotor after the source as 1. Keep the later rotors neutral. Zero remains
nonneutral through the first update under either kick. The new first
arrival is therefore independent of all upstream actions. For
j = 3r−1 or 3r the reading theorem gives

    T(j) = B − 2 floor((j + F(r))/2).

Two readings determine F(r). With the previously recovered count
k = F(r−1), use just the member of the pair with j+k odd. Then

    B + 1 − T(j) − j − k = 2 (F(r) − k).

The result is zero or two. Repeat for r from 1 through m−1. The baseline
already supplies the final total, so the last disagreement follows by
subtraction. For 100 boundaries, one baseline and at most 99 internal
trials recover all 100 decisions. No optimality claim is made.

Lean proves the feedback classification, first-arrival law and both
decoding identities. The Python tests run the sequential protocol on all
layouts through six boundaries. Each trial assumes reproducible clock
initialisation, a known origin and the ability to change the preparation
at an identified interior site. This is an access distinction in a model,
not evidence that biological or physical systems implement the protocol.

Run atlas/check-slip-junction.sh, atlas/check-slip-feedback.sh and
python3 -B -m unittest atlas/test_slip_feedback.py.
