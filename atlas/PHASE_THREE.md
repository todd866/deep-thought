# Pairwise interactions raise the noise threshold by 50%

Three independent signs a, b, c each take values ±1, as in the
[phase packing model](PHASE_PACKING.md). Record two simultaneous real
numbers in [−1,1]. Each can suffer an arbitrary error of magnitude at most r.
The aim is to recover all three signs for every input and allowed error.

| Fixed sensor | Sharp condition for guaranteed recovery |
| --- | --- |
| Two linear mixtures | r < 1/3 |
| Two outputs allowing pairwise products | r < 1/2 |
| Any two bounded functions | r < 1/2 |

The threshold itself is excluded because two closed error boxes can touch.

## How the third sign changes the measurement

When c = −1, return (a,b). When c = +1, return ((a+b)/2,(a−b)/2).
The first case uses the four corners of a square. The second uses the
four edge midpoints. The output location tells us which rule was used.
No preliminary reading of c is required. A single quadratic formula does it.

    x = (3a + b − ac + bc)/4
    y = (a + b + ac − 3bc)/4

At r = 1/2 each output can be rounded to ±1/2. Four possible rounded
records cannot identify eight inputs. This proves optimality even among
arbitrary fixed nonlinear sensors.

## Why linear mixtures fall short

A bounded linear row has absolute coefficients summing to at most one.
Each sign needs a coefficient larger than 1/3 in some row to survive
error 1/3. Two signs must share such a row. Choose their relative signs
to cancel as much as possible. In that row the residual plus the remaining
coefficient magnitude is at most 1/3. In the other row both the residual
and remaining magnitude must now exceed 1/3. Their sum is at most one,
so they too can cancel to within 1/3. Thus some two inputs have overlapping
error boxes. The linear code ((a+2b)/3,c) works below the threshold.

This is a gain in tolerance to errors added after encoding. It does not
price the multiplications, model noise in the signs, or cover sequential
feedback in the linear comparison.

[Lean](PhaseThree.lean) and [exact tests](test_phase_three.py).
Run `sh atlas/check-phase-three.sh` and `python3 -B -m unittest atlas.test_phase_three`.
