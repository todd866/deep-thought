# The exact cost of saving one shared bit

Keep the [one-way repeated magic square](SQUARE_REUSE.md#conditions) with **exact message privacy**. Allow occasional losses. Write $L_t$ for the probability of losing round $t$ under independent uniform questions. With at most $2^{n-1}$ possible shared initial states, the smallest expected number of lost rounds is

$$\boxed{\min\sum_{t=1}^n L_t=\frac16\left(\frac23\right)^n.}$$

The resource here is the size of the shared seed's support. Both players may use private coins and arbitrary local memory. The transmitted word must be independent of Alice's row string. No requirement is imposed on the distribution of the answers beyond legal parity. This is a bound on expected loss count. The attaining protocol can only lose once.

## A bound for any discrete seed

Let $p_k$ be the seed masses. We prove

$$\sum_k (p_k-2^{-n})_+ \le 3\sum_{t=1}^n (3/2)^t L_t.$$

For a fixed seed $k$ and binary prefix $w$ of length $t$, put

$$F_k(w)=\max_{x\in\{0,1,2\}^t} p_k\,P(M_{1:t}=w\mid K=k,X_{1:t}=x).$$

The empty prefix weighs $p_k$. For a parent $w$ of length $t-1$, fix a maximizing input prefix $x$. Write $a_{ib}$ for the same weighted probability of $wb$ on $xi$. Causality gives $a_{i0}+a_{i1}=F_k(w)$ for each row $i$. Hence

$$2F_k(w)-F_k(w0)-F_k(w1)\le \min_i a_{i0}+\min_i a_{i1}.$$

Indeed the maximum of either child over these three rows equals the parent minus the minimum of its sibling. Maximizing also over earlier rows can only increase the child.

For each $b$, restrict to seed $k$, earlier input $x$ and message $wb$. Conditional on those data Bob's column is still independent and uniform. His private history is independent of Alice's conditional on the fixed seed and message, since there is no return channel. The [weighted crossing bound](SQUARE_ADVICE.md#the-least-likely-row) charges at least $3^{-t-1}\min_i a_{ib}$ to the **unconditional** probability of a loss at tick $t$. The factors are the probability of a given row prefix and the uniform column factor. The charged events are disjoint across seeds and message prefixes at this tick. Prior losses are never conditioned away.

Let $D_{k,t}=2^{-t}\sum_{|w|=t} F_k(w)$. Divide the prefix inequality by $2^t$ and sum over parents. The drop in $D_{k,t}$ is nonnegative because neither child exceeds the parent. Summing those drops over seeds gives at most $3(3/2)^t L_t$. Privacy bounds $F_k(w)$ at depth $n$ by the common probability of word $w$ for every row string, so $D_{k,n}\le 2^{-n}$. Telescoping proves the claim.

With $N$ possible seeds the left side is at least $1-N/2^n$. When $N=2^{n-1}$ the largest weight on the right is $3(3/2)^n$, giving the stated lower bound.

## Every optimum defers the loss

The weights strictly increase. Equality with at most $2^{n-1}$ seeds forces $L_t=0$ for every $t<n$. The earlier messages inherit privacy by causality. Applying the [perfect-play bound](SQUARE_REUSE.md#one-fresh-bit-per-round-is-necessary-and-sufficient) to that prefix forces exactly $2^{n-1}$ seeds with equal mass. Every earlier word of length $n-1$ can be forced under each seed and hence has probability at least $2^{1-n}$. Thus the first $n-1$ transmitted bits are jointly uniform. This conclusion holds even if the protocol uses arbitrary private memory.

## Match it with a single parity constraint

Share a uniform even-parity binary word of length $n$. Only $n-1$ fair bits are needed because the final bit is determined by the others. In each round use the [special-column strategy](SQUARE_ADVICE.md#the-least-likely-row). For row zero or one Alice names the opposite row. For row two she names either with equal probability. She sends the name XOR the current pad bit. Bob undoes the XOR and puts the sole possible disagreement at the decoded row in column two.

If row two occurs anywhere, one private fair coin randomizes the parity of the names. XOR with a uniform even word then gives a uniform message word. No loss occurs. If row two has never appeared through the last round, Alice flips the last transmitted bit with probability one half. This is causal and again produces a uniform word. A loss occurs exactly when this flip happens and the final column is two. Thus the expected count is $(2/3)^n/6$.

At ten rounds, the optimal expected count is $512/177147$, about 0.00289. Conditional on avoiding row two throughout, this protocol loses the last round with probability $1/6$. Comparing these two sampling designs tests the proposed mechanism directly.

## Equality for intermediate biases

Give each even key mass $(1+b)/2^n$ and each odd key mass $(1-b)/2^n$ for $0\le b\le1$. If row two never appears, flip the last bit only on even keys, with probability $b/(1+b)$. This transfers precisely the excess mass to each odd neighbor. The word stays uniform. The excess on the left of the inequality is $b/2$ and the loss is confined to the last round with probability $b(2/3)^n/6$. This saturates the weighted bound for every bias.

The [implementation](square_parity.py) and [exact tests](test_square_parity.py) enumerate all row words, positive-mass keys and possible messages for horizons one through four at three biases. The proof for arbitrary horizons is on this page. No property of a quantum device is assumed.

[Which histories carry the loss?](SQUARE_FIBERS.md) At every optimum the final loss is confined to histories where the earlier rows and messages together determine the seed. Elsewhere no seed can have posterior mass above one half.
