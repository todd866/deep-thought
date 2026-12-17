# A second copy gives a price to an otherwise invisible intervention

Use the [matched preparations](SQUARE_BASIS.md). Draw one fair label and supply two copies independently conditional on that label. Only A,C,D play. They earn one unit for guessing the common label. The same preparation and intervention apply to both copies. Before and after means comparison across experiments on fresh inputs. No post-measurement state is reused.

| Preparation | One copy | Two copies, local operations and classical messages | Two copies, joint access |
|---|---:|---:|---:|
| I | 60% | 60% | 61% |
| I after XX dephasing on AB | 60% | 60% | 60% |
| II, either way | 60% | 60% | 60% |

The intervention acts before B is discarded and its outcome is unavailable. Every group's one-copy score stays fixed. At a fee of 0.005 for one joint measurement across the readers, a team with preparation I pays before dephasing and declines afterwards. A team with II declines in both cases. There is no requirement to join the two copies in a single quantum operation.

## What breaks the tie?

Treat 00 and 11 on CD as one logical qubit. The reduced states have the form

$$ρ_s=(I+(-1)^s c X⊗X-b Y⊗Y)/4.$$

Here $c=1/5$. In I the two complementary off-diagonal entries for label zero are 4/40 and 0. Thus $b=1/5$. After the intervention both entries are 2/40 so $b=0$, as for II. More generally take $b,c≥0$ with $b+c≤1$.

Measure the commuting products $X⊗X,Y⊗Y$ on one copy, with outcomes x,y in $\{+1,-1\}$. The probabilities are $(1+(-1)^s c x-b y)/4$. The sign x is a vote. Its reliability is higher when $y=+1$ because conditional advantage is $c/(1-b y)$ whenever the conditioning event has positive probability. On two copies use the first vote if its y is positive, otherwise use the second vote. It never chooses a less reliable vote. A tie in reliability can be settled either way. The second vote can be obtained locally by multiplying X outcomes on A,C,D.

This rule is optimal even against arbitrary collective quantum measurements. The states are diagonal in the same basis, so any measurement is a classical processing of the basis outcomes. For two conditionally independent votes the larger likelihood ratio in absolute log units decides a disagreement. The winning probability is

$$\frac12+\frac c2+\frac{bc}{4}.$$

Indeed the first vote on positive y contributes unconditional advantage $c/2$ and the second is used with probability $(1+b)/2$. The endpoint with a deterministic vote follows directly or by continuity.

## Why local memory and classical messages cannot recover the bonus

Allow A to combine its two systems and let C and D even merge into one laboratory. Allow unlimited classical messages but no extra shared entanglement. The following bound uses the positive partial transpose relaxation familiar from [quantum data hiding](https://arxiv.org/abs/quant-ph/0103098). For the effect E declaring label zero, both E and its partial transpose on A's laboratory lie between zero and identity. Each branch of a local protocol gives a positive product effect, and the same argument applies to its complement. The bound also holds for limits of such protocols.

Order the one-copy basis by $(x,y)=(++,+-,-+,--)$. Put $y=(1,-1,1,-1)^t$ and $K=I-yy^t/2$. Transposing A preserves the X and Z products and negates the Y product, giving K on diagonal coefficients. On a two-copy diagonal operator with coefficient table B, the partial transpose Γ therefore gives $KBK^t$.

Write the difference $ρ_0^{⊗2}-ρ_1^{⊗2}=A_0+Γ(B)$ with diagonal tables

$$B=\frac{bc}{2}\,diag(1,0,-1,0),\quad
A_0=\frac c4\begin{pmatrix}
1-b&1-b&0&0\\
1-b&1+b&0&0\\
0&0&-(1-b)&-(1-b)\\
0&0&-(1-b)&-(1+b)
\end{pmatrix}.$$

The sum of positive entries is $c-bc/2$ for the first term $A_0$ and $bc/2$ for B. Moving Γ onto E inside the trace bounds the difference in acceptance probabilities by c. Reading just the first X vote locally attains it. This proof allows memory inside each laboratory. It does not cover a quantum communication channel or prior entanglement between laboratories.

[Exact checks](test_square_repeat.py) derive the probabilities from the four-qubit matrices, enumerate the strategy and check the partial-transpose certificate. Independent labels or correlated copies require a different calculation.

[Timing with a reversible source](SQUARE_TIMING.md) keeps the one-reading states fixed while changing which reading merits joint access.
