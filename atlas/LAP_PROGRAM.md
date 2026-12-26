# A clock that executes a program in pulse timing

Take a six-tick lap with three consecutive signal ticks. There are three legal input words.

| Offset | Input | Register operation on x modulo M |
|---:|---|---|
| 0 | 111000 | A sends x to −x |
| 1 | 011100 | B sends x to 1−x |
| 2 | 001110 | C exchanges 0 and 1 |

Assume M ≥ 2. The writer receives one binary signal at each tick. No offset, lap number or instruction is supplied separately. The visible display reports the lap modulo L ≥ 2, regardless of the program.

For example, in a five-value register starting at zero, the first word leaves zero and the second writes one. A later C exchanges these outcomes. The visible clock is identical throughout both histories. An independent register readout can distinguish them.

## Mechanism and cost

For any odd width w take a ring of Lw positions and an M-valued register. The lap lasts 2w ticks. On silence, advance the ring by one. On signal, keep the position still and apply the permutation indexed by its position modulo w. Each update is reversible. The displayed label is the ring position divided by w, rounded down.

At a boundary the position is a multiple of w. A signal starting at offset a therefore applies gate a exactly w times. If each gate is an involution, the net effect is one application. Exactly w silent updates advance the clock one label. The same construction works for a list of instructions of arbitrary length.

The joint state count is LwM. The [memory lower bound](LAP_RIGIDITY.md) requires this many states whenever all M register values are permitted at each displayed boundary. Programming by timing adds no writer states to that storage requirement. The bound charges neither the external signal generator nor the cost of implementing a permutation.

## What three timings can express

Applying A then B increments modulo M. Reversing that order decrements. To swap adjacent register values k and k+1, decrement k times, apply C and increment k times. Adjacent swaps suffice to sort any ordering, and reversing the sorting operations implements the desired permutation. Thus these three timings generate all M! permutations on the register. This elementary group argument was independently checked by Gemini. It concerns finite reversible computation with an external program.

Program length can reveal information. For M = 3 the first step offers only two distinct permutations since B and C coincide. All three instructions are odd permutations, so the parity of the result reveals the parity of the program length. For a common finishing time, choose w = 5 and add identity instructions at offsets 3 and 4. Every permutation then has a program of the same length after padding. For instance, at most M(M−1)/2 adjacent swaps of at most 4(M−2)+1 instructions each suffice. This is an existence bound.

## Verification

[Lean](LapProgram.lean) proves the clock invariant, the exact operation selected by a pulse, composition for every finite list of involution instructions, and availability of all register values at each label. The generation and padding arguments above are on paper. [Tests](test_lap_program.py) simulate binary tick inputs, enumerate the generated permutations for M from 2 through 8, check the three-value parity obstruction and verify a common finishing time through M = 7 with five offsets.

Run [the Lean checker](check-lap-program.sh) and `python3 -B -m unittest atlas.test_lap_program`.

[An internal pulse source](LAP_SOURCE.md) replaces live delivery of instructions with a reversible tape and counts the states required for repeating programs.
