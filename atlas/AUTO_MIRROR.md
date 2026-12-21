# An internal controller can return unchanged after reversing a memory

The [switching theorem](SWITCH_WORD.md) used a supplied command at
each block boundary. Here one fixed reversible update advances the
memory and its controller together. After preparation there is no
external command sequence, reset or time-dependent switch.

## One device, three starting phases

The controller cycles through AAB, ABA and BAA, emitting the first
letter of its current window. Use the same six-label memory for all
three preparations. At the same initial memory port, after three blocks,

| Initial controller | Final controller | Final memory port |
|---|---|---|
| AAB | AAB | Opposite |
| ABA | ABA | Original |
| BAA | BAA | Opposite |

The two starts beginning with A even agree on the first command.
Their relative phase with the memory matters. The controller repeats
its cycle. The AAB preparation returns the joint device to the initial
pair after six blocks. These particular trajectories are checked in
[Python](test_auto_mirror.py).

## Where the asymmetry resides

At the level of registered blocks, x is the memory port and y is the
controller state. Let B pair memory ports at blanks and U(c) pair them
at the far ends of the memory paths. All these pairings are involutions
without fixed points. The controller has two involutions J and K, which
may have fixed points. Its emitted command g(y) must satisfy g(Ky)=g(y).
The complete device has two static pairings

    gate(x,y)   = (U(g(y)) x, K y)
    mirror(x,y) = (B x, J y).

Apply gate then mirror. The command condition makes gate undo itself.
Each joint pairing moves every state because its memory component
does. Hence the [two-pair obstruction](PORT_PAIRS.md) applies. No
forward run reaches the mirror of its complete initial state.

Suppose the controller returns exactly after k positive steps and the
memory reaches its opposite port. Then J y differs from y. More
strongly, the controller starting from J y emits the original commands
backwards, and those signals differ at some position within k steps.
The directional distinction can be detected even if a single current
command hides it. The controller keeps the distinction through the
cycle. The theorem gives no heat or energy accounting.

## Exact controller cost

For a prescribed word w of length k, demand that the controller emit
it and return to its initial state after k steps. Count the distinct
cyclic rotations of w and of its reversal together. This number is
**exactly the minimum controller state count** in this model.

Every such window occurs from some controller state, since starting
later rotates the sequence and J reverses it. Different future outputs
require different states. Conversely, use the distinct windows as
states. J reverses the window. K keeps its first letter and reverses
the remaining letters. J after K rotates left by one. This attains
the count even if the word has a shorter period.

| Word | Minimum states | Can some memory flip on this word? |
|---|---:|---|
| AAB | 3 | Yes |
| ABA | 3 | No |
| ABC | 6 | Yes |
| ABCABC | 6 | Yes |

Reversal being a rotation saves controller states. Being a palindrome
at the chosen starting phase forbids the flip. These conditions differ.
For every nonpalindrome the smallest controller suffices with a suitable
memory of 2k labels. The memory can depend on the word. The result
optimises only the controller and assumes a controller unaffected by
memory feedback.

## Scope and checks

The ordered commands are encoded in a fixed transition law and starting
state. The theorem does not explain how that wiring is selected or
why traversal occurs. One update here is a whole memory block. The
earlier switch construction implements each block with fixed sites,
but the joint proof does not derive a microscopic coupling that holds
the controller steady between boundaries.

[Lean](AutoMirror.lean) proves the joint obstruction, observable witness,
construction and exact controller cost. Run atlas/check-auto-mirror.sh
for 20 audited results. Run python3 -B -m unittest atlas.test_auto_mirror
for exhaustive controller searches through five binary and four ternary
states, and the closed construction on all ternary nonpalindromes of
length two through six.
