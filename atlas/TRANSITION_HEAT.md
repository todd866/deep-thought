# How a thermal bit can organise a whole sequence of mistakes

The [reversible observer](TRANSITION_ERRORS.md) gets n independent fair
binary samples and one fixed terminal bit. It reports whether the signal
changed at each step. Let E be its string of mistakes, with one for a
wrong report. Even if each mistake is a fair coin, the joint law can
have an entropy deficit

    G = n ln 2 − H(E).

G measures departure from uniformity. A systematic inversion also counts,
so G alone is no measure of effective prediction or useful work.

## A finite thermal bound

Split the hardware into a register M and a finite bath B. Initially
their joint distribution p is a product. The bath is Gibbs with
probabilities proportional to exp(−βEᵦ). The register can start in any
distribution. All hardware updates are permutations conditional on the
incoming sample. The register returns to its initial distribution at
the end. Let q be the final joint hardware law and Q the increase in
mean bath energy. Then, in natural logarithms,

    G + D(q || p) ≤ βQ,        and G > 0 implies G < βQ.

[TransitionHeat](TransitionHeat.lean) proves this using the earlier error
bijection. Entropy conservation and subadditivity bound G by H(q)−H(p).
Expanding the Gibbs log density gives the exact identity
βQ = H(q)−H(p) + D(q || p) since the register terms cancel.
Any positive gain forces q ≠ p and makes the relative entropy strictly
positive. Correlation between M and B at the end is allowed.

Here βQ is a bath energy change computed with a fixed energy function.
The model supplies no energy-conserving interaction or work source.
Heat in the usual thermodynamic interpretation requires a bath with no
direct work applied to it. Returning a register distribution does not
reset the bath. The setup does not price preparation, observation,
coupling, control or reuse across successive blocks.

## Arbitrary correlation order with fixed bath energy change

Take n ≥ 2. Use n−1 independent fair memory bits m and one independent
thermal bit z with probability u of excitation. Encode these as the
n-bit word (m, z XOR parity(m)). This is a reversible change of
coordinates. The parity of the word is z.

At each sample a, rotate the last encoded bit to the front and XOR it
with a. Guess the change by XORing the new front with the next sample.
Apply the same rule each step. The error on each step is the displaced
bit. In newest-first order, after n steps the errors form the original
word, and the final encoded hardware is the input word XOR that word.

[ThermalTape](ThermalTape.lean) proves the trajectory identity, the
factorisation of the output law and the missing-coordinate identity.
For every fixed final hardware state, summing over either value of any
one omitted error bit gives the same mass for every remaining word.
Thus even n−1 errors and the final hardware together reveal no initial
bath bias. The full error parity recovers z exactly. The final hardware
is uniform and independent of the errors. The following evaluations
of the resulting probabilities are paper calculations.

For a gap βΔ = ln 3, u = 1/4. The final bath is fair, so

    βQ = (ln 3)/4 ≈ 0.274653
    G = ln 2 − h(1/4) ≈ 0.130812
    D(q || p) = (ln (4/3))/2 ≈ 0.143841.

The corrected inequality is attained. Each report alone is right half
the time. The parity of all reports predicts the parity of all changes
with probability 3/4. That target reduces to the XOR of the two endpoints.
The example isolates correlation order and gives no computational
speedup. The chosen bath energy change stays fixed while the register
and number of interactions grow with n. The construction supplies the
coupling and the block boundary. It does not explain their emergence.

## Checks

Run atlas/check-transition-heat.sh and atlas/check-thermal-tape.sh.
The separate Python tests in atlas/test_transition_heat.py check every
pair of permutations on four hardware states with a fixed readout and
two samples. Of 576 pairs, 252 restore the register distribution, 104 of
those produce positive G and 20 of the 104 have both error marginals
fair. The parity device is exhaustively tested at lengths 2 through 7.

[The memory lower bound](PARITY_SIZE.md) shows that the construction
uses the smallest possible hardware for stream-independent error parity
with both terminal bits allowed. Uniform final hardware is forced at
that minimum.
