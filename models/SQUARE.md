# What a third register costs in the magic square

Each player can look equally capable in isolation while the pair loses the ability to coordinate. This experiment keeps the local measurements and the distribution of each player's complete answers fixed. It changes which information another physical system can recover.

## The external benchmark

Alice gets one row and Bob one column of a three by three square. Each reports three signs. The row product must be positive and the column product negative. They win when the signs agree at the intersection. Questions are uniform, independent of the shared preparation, with no messages between players during a round.

For any classical state, including the local random tapes, write down each player's three possible replies. Perfect agreement would make the two tables identical. Multiplying all entries by rows gives +1 and by columns gives −1. Even when the hidden state has arbitrarily many coordinates and changes reversibly, at least one of the nine comparisons must fail. [SquareLocal](SquareLocal.lean) proves the bound, an attaining plan and the extension to a common average over hidden states. Dependence of the answers on a remote question or of the preparation on the question pair changes the model.

[Google's report](https://research.google/blog/a-game-you-cannot-win-unless-you-have-a-quantum-computer/) gives 98.30% on Willow over 100,000 repetitions of each of the nine settings. The [paper, Fig. 1 and Table 1](https://arxiv.org/pdf/2512.02284#page=2) describes four qubits on the same processor. Within each context the operators commute. There is no common classical assignment of signs across all contexts. The larger processor experiments in the [Science article](https://www.science.org/doi/10.1126/science.aec3042) concern other tasks.

## Change the preparation only

Start with two Bell pairs. Attach a third register by a controlled operation in the computational basis. With unit register vectors $e_x$ the state is

$$
\frac12\sum_{x=0}^3 |x\rangle_A |x\rangle_B |e_x\rangle_E .
$$

The players have no access to $E$. Nobody needs to read it. Tracing out the other two systems leaves each player with $I/4$ for every choice of vectors. Each player still gives each of the four legal answers to their question with probability one quarter.

Use the operators of Table 1 throughout. Each is a real symmetric signed permutation. For a given shared cell the signs on the two sides cancel. The correlation is the average real overlap between branches paired by its permutation. Three cells leave the basis index fixed. Each nonzero two-bit XOR mask occurs twice among the other six. Consequently the mean win rate is

$$
p=\frac12+\frac{12+2\sum_{x\ne y}\operatorname{Re}\langle e_x,e_y\rangle}{72}
  =\frac{20+\|e_0+e_1+e_2+e_3\|^2}{36}.
$$

The sum uses ordered pairs. The [exact matrix test](test_square_record.py) checks the coefficient of every overlap for every setting using the joint outcome projectors. [SquareTag](SquareTag.lean) proves the geometry and bounds from the three pairings. The matrix calculation and the Lean proof are separate checks.

**One monitored bit.** Let the first two branches have register state $a$ and the last two $b$. Then $p=(7+2r)/9$ with $r=\operatorname{Re}\langle a,b\rangle$. The fixed protocol beats the classical ceiling exactly when $r>1/2$. A reversible, controlled rotation with real amplitudes can vary this overlap. Reversing the coupling while the register is still available restores the original two pairs.

**Any perfectly distinguishable pair.** If even two of the four register states are orthogonal, the norm of their sum is $\sqrt 2$. The remaining two unit vectors can add at most two. Thus $p\le(26+4\sqrt2)/36\approx87.94\%$, strictly below $8/9$. Both remaining vectors along the normalized sum attain the bound. The formula is symmetric under all permutations of the four labels.

The [resource comparison](SOLO.md) separates an intact Bell pair from the shared classical bit left by a balanced copy. Under a uniform-reply requirement the classical record changes what the pair can achieve.

## Exact discrete checks

For a two-bit register initialized to zero, XOR a label $f(x)$ into it. Equal labels retain their mutual coherence. Distinct labels give orthogonal register states. If the label classes have sizes $n_k$, the squared norm above is $\sum_k n_k^2$.

| Sizes of classes | Label maps | Fixed win rate |
|---|---:|---:|
| 4 | 4 | 1 |
| 3 + 1 | 48 | 5/6 |
| 2 + 2 | 36 | 7/9 |
| 2 + 1 + 1 | 144 | 13/18 |
| 1 + 1 + 1 + 1 | 24 | 2/3 |

[Replay](square_record.py) checks all 256 label maps with rational arithmetic. Repeating the same XOR before play uncouples the register. The tests also enumerate all 4,096 legal deterministic classical plan pairs.

```sh
python3 -B models/square_record.py
python3 -B -m unittest models.test_square_record
```

These are predictions for a specified preparation and measurement plan. With both bits copied, the players share a classical mixture of matching basis states. They can switch to an optimal classical plan and win 8/9. [Replanning](REPLAN.md) beats 8/9 for every partial copy in the table, while preserving uniform individual answer laws. The formula does not optimize over alternative strategies or diagnose errors on Willow. [Earlier work on noisy magic squares](https://arxiv.org/abs/1001.0295) also studies channel dependence.

For a test of strategic capacity, prepare matched pairs, vary only the coupling to the third register and compare their joint score before and after reversal. Retain the individual answer distributions as controls. To study an incentive, specify who can enact or reverse that coupling, what it costs and what each stands to gain. The cooperative game alone supplies no such incentive. It also supplies no mechanism selecting a spacetime dimension.

[A clue about the current row](SQUARE_ADVICE.md) gives a classical simulation of the full ideal answer law. The message can appear independent of every visible variable jointly. Replacing it with independent randomness restores the classical ceiling.

[A four-setting phase scan](SQUARE_SCAN.md) distinguishes an unread copy from a reversible phase offset even when all the original joint answer probabilities coincide.
