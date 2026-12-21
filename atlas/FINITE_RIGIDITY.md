# When a finite record identifies a reversible controller

Suppose a controller emits the same length-m word twice in succession,
m positive. Each block consists of involutions K then J, with K preserving
the command. Let D count distinct rotations of the word and its reversal
together. The following statements hold even if we have no reset signal.

* At least D controller states are needed.
* With exactly D states, every state returns after m blocks. Its least
  period may be shorter.
* The whole controller, including the initial state, both involutions
  and the emission map, is unique up to a unique relabelling.
* The positions of hidden midpoint changes are exactly those detected
  by the [finite reflection test](HIDDEN_MOTION.md).

The state bound is attainable by the [window controller](AUTO_MIRROR.md).
This extends the earlier result that assumed a return before counting
states. Two copies suffice. We do not claim a shortest observation time.

## How the output determines the wiring

Label a state by its next m commands. The overlapping forward windows
include every rotation. To obtain the reverse of any observed window,
apply K to the state at its last command. Reversibility makes the next
m commands from there reproduce that window backwards. The reflected
states need not have appeared in the observed run.

At equality each distinct label occurs exactly once. The initial state
and the state m blocks later have identical labels and therefore coincide.
All states are reached from this cycle or its K reflection, so the return
holds everywhere. In these coordinates J reverses the whole label and K
keeps the first symbol and reverses the remainder. Emission reads the
first symbol. Any relabelling preserving these operations must preserve
the next m commands, which proves uniqueness.

## Where inference stops

For ABCABC the minimum is six states, even though the observed cycle
uses three. For AABAAB the minimum is three. The number of states is an
independent assumption when inferring a particular implementation.

With no size bound, append an integer q, initially zero. At the midpoint
replace q by −q−1. At the boundary negate it. Both operations are
involutions. Their composition advances q by one. The command ignores q.
Every output agrees forever, every midpoint moves and no full state
ever repeats. This deliberately unobserved coordinate illustrates the
limit of inference. It gives no evidence for such a physical coordinate.

[Lean](FiniteRigidity.lean) uses n = m−1. Run
`atlas/check-finite-rigidity.sh` and
`python3 -B -m unittest atlas.test_finite_rigidity`.
