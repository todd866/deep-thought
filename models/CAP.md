# How much does imperfect uniformity buy?

Keep the [classical shared-label game](LABELS.md), but require only that no particular legal triple on any individual question have probability above $c\in[1/4,1]$. This is an unconditional population probability over seeds and private draws. The questions are uniform and independent of the preparation. Players cannot communicate or discard trials. Conditional on the shared seed, their responses are independent.

**Claim (analytical proof below).** With at most $K$ shared labels, the exact optimum can be found by partitioning at most four cards. The full proof has not been checked in Lean. The [calculator](square_cap.py) uses rational arithmetic. The [tests](test_square_cap.py) compare its results with independent finite searches and actual joint answer laws.

| Cap per answer | One label | Two labels | Three labels | Four labels |
|---:|---:|---:|---:|---:|
| 25% | 50.000% | 66.667% | 77.778% | 88.889% |
| 26% | 50.062% | 66.741% | 78.296% | 88.889% |
| 30% | 51.556% | 68.889% | 82.222% | 88.889% |
| 1/3 | 54.321% | 74.074% | 88.889% | 88.889% |
| 40% | 56.889% | 77.037% | 88.889% | 88.889% |
| 50% | 66.667% | 88.889% | 88.889% | 88.889% |

The unrestricted 8/9 requires $\lceil 1/c\rceil$ labels and that many suffice. A laboratory application would need simultaneous uncertainty bounds on the answer probabilities and win rate. A raw sample maximum cannot stand in for a population cap.

## The calculation

Take $\lfloor1/c\rfloor$ cards of mass $c$ and one more with the positive remainder, if any. Partition them into at most $K$ groups. Each group of mass $w$ contributes

$$
f_c(w)=
\begin{cases}
7w & 0\le w\le c,\\
3w+4(2c-w)^2/w & c\le w\le 2c,\\
[3(4c-w)^2+4(w-2c)^2]/w & 2c\le w\le 3c,\\
7(4c-w)^2/w & 3c\le w\le 4c.
\end{cases}
$$

Maximize the sum over partitions. The winning probability is $(9+\sum f_c(w))/18$.

## Why this bounds arbitrary strategies

For a seed of mass $w>0$, each line has four weighted probabilities summing to $w$, individually in $[0,c]$. Temporarily drop the constraint that the masses for each answer across seeds must also total at most $c$. The conditional score is separately linear in the six line distributions by conditional independence. A maximum occurs with each line at a vertex. Two entries strictly inside the interval would allow opposite perturbations, so at most one entry is interior. Every line therefore uses the same four masses up to permutation.

Pass to signs with Alice's triples of product +1 and Bob's of product −1. Each cell on a line splits the four legal replies into two pairs. The three splits exhaust the three possible pairings. For sorted weighted probabilities $a\ge b\ge d\ge e$, the absolute **weighted** means are thus

$$A=a+b-d-e,\qquad B=a-b+d-e,\qquad C=|a-b-d+e|.$$

Here $A\ge B\ge C$. Each vertex in the four intervals above has $B=C$, respectively giving $(A,B)=(w,w),(w,2c-w),(4c-w,w-2c),(4c-w,4c-w)$.

For nonzero means the product of the three signs on any row is the same constant, and on any column it is its negative. To see this, assign the weights in order to +++, +−−, −+−, −−+. Permuting the four assignments only permutes coordinates and flips an even number of signs. Indeed these 24 transformations act faithfully on the four triples and exhaust all permutations. Flipping one coordinate converts rows to columns. Multiplying across the six lines therefore forces at least one disagreement.

Write $u,v$ for the two weighted means at a cell. The weighted correlation is $uv/w$. Summing $|uv|\le(u^2+v^2)/2$ gives at most $3(A^2+2B^2)$ before division. One disagreement costs at least $2B^2$. If $B=0$ the deduction is zero anyway. The result $(3A^2+4B^2)/w$ is exactly $f_c(w)$.

Each piece is convex in $w$ since it is affine plus a nonnegative multiple of $1/w$ away from zero. Fix each seed's interval. If two weights are interior, transfer mass between them until one reaches an endpoint, choosing the better endpoint of the feasible transfer interval by convexity. Iterate. All but at most one weight are multiples of $c$. Such weights are exactly group masses obtainable from the cards above, allowing empty groups. This proves the upper bound. Also $f_c(w)<7w$ for every $w>c$, proving the label requirement.

## Why the relaxation is tight

Use the [four masks](LABELS.md) on an eight-win table with its sole mismatch at $(0,2)$. Sort groups by decreasing size and cards within groups by decreasing mass. Assign keys 00, 01, 10, 11 in that order, leaving unused keys at zero mass. Share the group with probability equal to its mass. Draw independently from the group in proportion to card weights.

Every line maps distinct keys to distinct answers, so the original unconditional caps hold. For a group with at least two cards, its largest two keys have the same first bit. This works for two pairs because the second pair occupies 10 and 11. Therefore the first mask coordinate has absolute weighted mean $A$, and the other two have magnitude $B$. Singletons have equal magnitudes everywhere. The two players use the same mask at each intersection, so magnitudes align and the sole negative contribution lies at mask coordinate $(0+2)\bmod3=2$ of magnitude $B$. The construction attains every term of the bound simultaneously.

## A finite record

[The sampling check](square_sampling.py) accepts equal positive counts $n$ for each of the nine question pairs. Use independent repetitions of the same strategy with fresh seeds, randomized order, predeclared sample size and no selective reporting. Assume local responses depend only on the local question and available resources. A hidden shared schedule or a drifting strategy can violate the model. The checker validates counts and parity, but cannot verify the experimental assumptions.

For a predeclared error budget $\alpha$, take integer $b$ with $25\cdot2^{-b}\le\alpha$. Use radius $\sqrt{b/(2N)}$ rounded upward, once downwards from the win fraction ($N=9n$) and upwards from each of the 24 answer fractions ($N=3n$). Clip to the probability interval. Compute the envelope using the largest upper answer bound. Exclude a label budget only if the lower win bound strictly exceeds its envelope. Excluding four rules out all classical label counts under the assumptions.

For completeness, each Bernoulli indicator has centered log moment generating function zero with zero derivative at the origin. Its second derivative is a tilted Bernoulli variance, at most $1/4$, so its value is at most $\lambda^2/8$. Independence and exponential Markov with $|\lambda|=4r$ give either one-sided deviation bound $e^{-2Nr^2}\le2^{-b}$ at this radius, including nonidentical win probabilities. A union bound covers all 25 events at once. The same simultaneous event covers every label comparison since the optimum is monotone in the cap.

[The synthetic controls](test_square_sampling.py) feed in a balanced four-mask table and a deliberately nonlocal alteration. They check decision logic, not experimental coverage. No Willow trial logs were used.
