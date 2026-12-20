# How far from equilibrium must a reliable memory start?

Take H ≥ 2 equally likely histories and a finite memory. Its initial law P is independent of the history. Each history selects a permutation of memory states preserving the same strictly positive reference law Q. The decoder sees only the final memory and always guesses one history. Let s be the probability of guessing the entire history correctly.

The [capacity bound](RECORD_CAPACITY.md) concerned perfect recovery. Allowing errors gives a sharp quantitative tradeoff. With natural logarithms and zero-mass terms interpreted by continuity,

    KL(P || Q) ≥ s ln(sH) + (1−s) ln((1−s)H/(H−1)).

This is the binary relative entropy of success versus chance. The argument is a finite log-sum inequality applied separately to correct and incorrect guesses. Under Q the final state has the same distribution for each history, so success is exactly 1/H. The Lean definition `hit` sums success over histories and `accuracy` divides by H.

## Equality at every accuracy

Use H memory states, one per history, with uniform Q. Choose one starting state a. For each history h, use a permutation sending a to h, for example swapping a with h. Read the final state directly. Start at a with probability s and split the remaining mass equally over all other states. Only a decodes correctly. The theorem `sharp` verifies equality for any such permutations. The fixed binary writer in the capacity note also meets this condition when its states are labelled by the words.

## What the energy claim requires

Set τ = k_B T > 0. Assume fixed energies E and Gibbs equilibrium, meaning E(x) + τ ln Q(x) is constant. Define F(P) as the mean energy plus τ times the mean log probability. The theorem `gibbs` gives F(P) − F(Q) = τ KL(P || Q). Thus `energyBound` lower-bounds the initial excess free energy.

For 1,024 equally likely histories, the sharp minimum in units of k_B T ln 2 is 4.001 at 50% success, 8.531 at 90%, 9.819 at 99%, and 10 for perfect recovery. The construction attains these values with equal state energies.

The bound concerns preparation. For each fixed history the permutation preserves relative entropy (`conditional`). Averaging over unknown histories can change the memory distribution. No heat per write, work protocol or erasure cost is specified.

The assumptions matter. If the initial memory already equals the random history, its marginal can be uniform and recovery perfect with an identity update. This violates independence. A driven device that changes the reference law also falls outside the theorem.

[Lean source](RecordDivergence.lean) · [Finite controls](test_record_divergence.py)

Run `sh atlas/check-record-divergence.sh` and `python3 -B -m unittest atlas.test_record_divergence`.
