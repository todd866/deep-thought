# Which harmonics use every available phase distinction?

[Lean](HarmonicTower.lean) · [Independent checks](test_harmonic_tower.py) · [Earlier finite obstruction](HARMONIC_GRID.md)

One oscillator has N = q^d equally spaced possible phases, with d ≥ 1
and integer q ≥ 2. A readout consists of d integer harmonics. For every
pair of distinct inputs, some output must differ by at least 1/q turn
in circular distance. This meets the counting bound of q^d cells from
dividing each output circle into q half-open arcs.

## Exact classification

The readout works if and only if, after reordering, its harmonic orders are

    b₀, q b₁, q² b₂, …, q^(d−1) b_(d−1)

with every b coprime to q. Multipliers may differ between levels.
Orders can be reduced modulo N. The theorem uses nonnegative integers.

At q = 6 and d = 2, orders 5 and 6 distinguish all 36 phases.
Orders 2 and 6 lose the half-turn difference entirely. At q = 3 and
d = 3, orders 1, 3, 9 work, as do 2, 6, 9. Raw powers are one choice.
If orders are also capped at q^(d−1), the top order must equal the cap.

## Proof structure

1. Work in integer grid units with H = N/q. A difference has circular
   distance below H exactly when it is the difference of two offsets
   in 0,…,H−1. The theorem `circular` checks the equivalence.
2. Translate a d-dimensional box of side H to each harmonic output.
   Separation gives disjoint boxes. Their total size N H^d equals N^d,
   so the boxes tile the finite torus.
3. Suppose two vectors of base-q digits have the same weighted sum of
   harmonic orders modulo N. Their difference supplies a nonconstant
   Fourier character constant along each translate of the harmonic
   subgroup. Its sum over the torus vanishes, while summing over the
   tiling yields N times a product of nonzero geometric sums. This
   contradiction proves uniqueness of all digit sums.
4. There are N digit vectors, so the sums exhaust the cyclic group.
   For each divisor D > 1 of N, testing a character of order D forces
   some order h with D dividing qh and D failing to divide h.
   Testing successive powers of q assigns exactly one output per level.
   If a multiplier at level i shares a factor p > 1 with q, testing
   D = p q^i forces the same defect one level lower. Descent rules it out.
5. Conversely, suppose a grid difference escapes every output.
   Starting with the highest level, each missed distinction forces
   another factor q into the difference. After d levels it is zero
   modulo N. These implications are combined in `classification`.

The proof is specific to simultaneous harmonic readings of a regular
cyclic grid at full capacity. It supplies no claim that nature selects
a particular base, that frequencies are independent, or that this
classification is new in the literature. It gives a precise reason
prime factors matter to distinguishability even at composite resolution.

Run `atlas/check-harmonic-tower.sh` and
`python3 -B -m unittest atlas/test_harmonic_tower.py`. The second
test file compares all 348,659 ordered arrays across (q,d) = (2,4),
(3,3), (4,3) and (6,2) against direct circular distances.
