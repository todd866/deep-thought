# A collision in the reading, an exchange in the plane

Two continuous scalar traces that reverse their order must coincide somewhere.
A second coordinate allows them to exchange positions while keeping their full
separation constant. The same construction implements every permutation in
[hidden wiring memory](MOMENT_MEMORY.md) using a sequence of coupled rotations.

## One pulse

Each site carries a pair of real numbers. Choose two sites with states z and w.
With J(x,y) = (−y,x), apply

    z′ = J(z − w)/2
    w′ = J(w − z)/2

and leave all other sites fixed. The centre stays fixed and the difference
rotates at unit angular speed. Lean checks the explicit solution, its
derivatives, composition in time, reversibility and preservation of distance.

For example, start with (0,0) and (2,0).

| Phase | First site | Second site | Sum |
|---|---|---|---|
| 0 | (0,0) | (2,0) | (2,0) |
| π/2 | (1,−1) | (1,1) | (2,0) |
| π | (2,0) | (0,0) | (2,0) |

At the apparent collision, the entire initial difference is in the second
coordinate. The ordinary collective reader remains constant throughout.
Measuring both coordinates of an individual site would reveal the motion.

## A bank of sites

Start with distinct scalar labels on the horizontal axis. During any pulse,
all sites remain pairwise distinct, including the stationary spectators.
After half a turn the bank is on the axis again, with two labels exchanged.
The same argument therefore applies to every subsequent pulse.
For any initial and target permutations there is a sequence of pair choices
that works for every label vector. Distinctness is needed to distinguish
permutations from their stored values.

The continuous state stores the assignment of values to sites. The proof
does not change physical wiring. A controller selects the pairs and stops
each pulse at π. The model assumes idle sites retain their states. Autonomous
selection, timing errors, and thermodynamic costs remain separate questions.
The time variable is an explicit evolution parameter.

[MomentExchange.lean](MomentExchange.lean) contains the proofs. Run
`sh atlas/check-moment-exchange.sh` to check them and audit their axioms.
