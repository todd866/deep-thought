# Two rigid rotors, eight private rounds, one early sample

A finite observation deadline can defeat a source with enough randomness for the entire game. In the [binary one-way game](SQUARE_REUSE.md#conditions), two rigid rotors with one fixed semicircle reader each can support eight rounds of perfect play and complete message privacy with **one warm-up sample**. Starting the readers on round one makes this impossible. Both schedules use exactly eight pairs of readings.

## What the players can access

Each rotor has a random initial phase in turns and a known fixed angular increment. Both players get identical local copies of the same two binary readings at each sample. They can remember the entire prefix and use independent private coins. Their only other common data are deterministic. The rotors evolve independently of the questions and the players. No analogue phase, extra shared clock noise or feedback is available. Sampling times and cuts are predetermined. Each bit uses a half-open semicircle, with a consistent endpoint convention.

We require the entire message word to be independent of the row string. The game still permits one binary message about each current row. This is a classical communication experiment. It does not satisfy the no-message condition of the quantum magic square.

## The penultimate deadline

At any deadline after $t$ rounds the observed shared prefix is a discrete seed for those rounds. Granting the players the prefix in advance can only help. By the [forcing bound](SQUARE_REUSE.md#one-fresh-bit-per-round-is-necessary-and-sufficient), every atom of this seed must weigh at most $2^{-t}$. Privacy passes to the prefix by marginalization.

Pull each sensor cut back to the initial phase circle. For $j$ readings there are at most $2j$ boundary points and therefore at most $2j$ binary records per rotor. Half-open cuts attach each boundary to its following arc. This argument also covers atomic and correlated starts. With $d$ rotors and $j$ samples per rotor a necessary condition is $(2j)^d\ge2^t$.

For two rotors at tick eight the maximum is $16^2=256$. Consequently every possible pair of 16 records must occur and all pairs must have probability $1/256$. At tick seven each rotor has at most 14 prefixes. Some prefix of each rotor therefore has two final extensions. Pair those two prefixes. All four combinations of their extensions occur, so this common observation weighs at least $4/256$. The seven-round limit is $1/128$. This contradiction holds for every initial law, including correlated phases, and even if each sample uses its own predetermined cut.

More generally, when $(2n)^d=2^n$ and $d>1$, saturation at the last tick forces a penultimate atom of mass at least $2^d/2^n$, exceeding $2^{1-n}$. For two rotors nine rounds are impossible even with all nine samples supplied in advance since $18^2<512$.

## Exact causal construction

Use two independent uniform phases and advance each by $-3/16$ turn per sample. Sample zero reads the initial phase. Report one on $[1/2,1)$. Over eight samples the pulled-back boundaries are every sixteenth of a turn. Write $c=\lfloor16x\rfloor$ for a rotor's initial cell. Assign a four-bit label whose high bit is $\lfloor c/8\rfloor$ and whose lower three bits encode the zero-based position of $c\bmod8$ in the list

$$0,\ 3,\ 4,\ 5,\ 1,\ 2,\ 6,\ 7.$$

This permutes the 16 cells. To obtain a label prefix, group cells with identical sensor histories. The [lookup tables](square_rotors.py) check that each group agrees on the required label bits. A single cell index is never passed to the online decoder.

| Label bit, high first | First sufficient sample count for this labeling | Game rounds using that bit from left then right |
|---|---:|---|
| 1 | 1 | 1, 2 |
| 2 | 4 | 3, 4 |
| 3 | 5 | 5, 6 |
| 4 | 8 | 7, 8 |

Take one sample before play, then one at the start of each of rounds one through seven. At round $t$ the players have $\min(t+1,8)$ samples. Interleaving the two labels now supplies a uniform eight-bit word on time. Use it in the [private pad strategy](SQUARE_REUSE.md) to win every round. The impossibility above does not depend on this particular labeling.

## A sharp margin for a discrete preparation

Instead prepare each rotor uniformly at the 16 cell midpoints. For arbitrary additive phase perturbations strictly below $1/32$ turn per reading, no bit changes because each sample remains at least that far from a threshold before perturbation. At equality adjacent initial midpoints can be displaced onto the same boundary throughout the run. Exact recovery of the intended labels is then impossible. If perturbations may depend on the initial state, merging just those two histories also breaks the 256-state requirement. The margin belongs to the midpoint preparation. Continuous uniform starts approach thresholds arbitrarily closely.

[Tests](test_square_rotors.py) check all 256 output words, all label deadlines, cell boundaries and the error collision. The rotor maps are bijections. All eight bits originate in the initial preparation. This model exhibits a limit on access to randomness, without any claim of entropy production or physical erasure.

[One conditional reference angle](SQUARE_RETUNE.md) lets both sensors start on round one. The first pair of readings cannot determine a successful schedule, but one comparison at tick two suffices.
