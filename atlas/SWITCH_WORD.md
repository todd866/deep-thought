# Command order can reverse a memory's orientation

Take a six-label [paired memory](PAIR_PROGRAM.md) with two settings A
and B. From the same blank port use one setting per complete block.

| Commands | Arrival |
|---|---|
| A A B | Opposite port of the starting blank site |
| A B A | Original port of that same site |

These runs use each command equally often, for equal durations. Both
end at a visually identical blank. Their next displayed messages differ.
Repeating either setting alone cannot reach the opposite port. The
example changes only the links between the far ends of the memory
arms, keeping all sites and their displayed labels fixed.

## Two exact questions

Let B denote the pairing of blank ports (unrelated to the command name
above). A command c chooses another pairing U(c). Each is an involution
with no fixed point. One block maps x to B(U(c)(x)). The target B(x)
reverses the initial port at the same site.

**Given a command sequence, can some device reach that target?**
Exactly when the sequence differs from its reversal. A palindrome
cannot work on any device. If it did, peeling equal commands off its
ends would leave reflected endpoints at each stage. The centre would
require a fixed point of B or of one command pairing. The empty
sequence also fails since B has no fixed points.

For the converse, a word of length k needs at most 2k labels. Pick
a mismatched pair of positions a and k−1−a. Index labels by a bit q
and a phase i modulo k. B flips q and negates i. Each U(c) reflects
i to k−1−i and flips q except at the chosen pair when c equals the
letter at a. The exception is symmetric and away from any fixed phase.
A block advances i by one and toggles q only on an exception. Starting
at (0,0), exactly one toggle occurs during the specified word. The
final label (1,0) is the mirror. For AAB choose positions 0 and 2.
ABA toggles twice on the same device. The construction can depend on
the word. The 2k bound is sufficient and makes no optimality claim.

**Given a fixed finite device, is there one conserved direction bit for
all settings?** Exactly when no sequence takes any start to its mirror.
A shared bit must change under B and stay constant across every command.
For sufficiency, a finite permutation can be undone by repeating it.
Reachable sets therefore partition the labels. B exchanges these sets
in pairs when no mirror can be reached. Choose opposite signs for the
two members of each pair. There is no preferred naming of the signs.

## What is supplied by the controller?

For every setting and any promised lifetime L ≥ 1, the same sites and
display implement a memory block of 2L+1 steps. In the Lean construction
a change of coordinates on the returning arm makes the site pairing
independent of the command. The link pairing carries the change.
The command is supplied at a blank and held for that block.

This is a limit on inferring a conserved direction from the behaviour
of individual settings. It does not demonstrate spontaneous direction
selection, thermodynamic irreversibility or a preferred arrow of time.
The controller supplies the ordered commands. Including its state in
an autonomous model is a separate problem.

[Lean](SwitchWord.lean) uses n+1 commands in the word theorem and lists
in the fixed-device criterion. Run atlas/check-switch-word.sh for 14
audited results. Run python3 -B -m unittest atlas.test_switch_word for
all ternary nonpalindromes through length eight, binary palindromes
through length seven on small devices, exhaustive two-setting checks
through six labels, and the two physical wiring sequences above.
