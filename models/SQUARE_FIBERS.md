# When the earlier record identifies the shared seed

Take any optimum in the [one-bit saving problem](SQUARE_PARITY.md). Put $d=n-1$ and $N=2^d$. Observe the earlier row string $x$ and earlier message word $w$, both of length $d$. Average over the final questions and all unobserved randomness. For each fixed $w$ the following is exact.

| Earlier rows | Posterior on the shared seed | Final loss probability |
|---|---|---:|
| Exactly $2^d$ strings | One seed has mass 1 | $1/9$ |
| Remaining $3^d-2^d$ strings | Every seed has mass at most $1/2$ | 0 |

For $n\ge2$ the entire $n$-bit message is uniform, including its last bit. Neither the row log nor the message log alone need identify a vulnerable run. The theorem uses the joint log and the protocol, without access to the actual seed. The players themselves need not observe this joint log.

## Why the risk is concentrated

The [equality argument](SQUARE_PARITY.md#every-optimum-defers-the-loss) gives perfect earlier play, a uniform seed and a uniform earlier word independent of all rows. Given $x,w$, Bayes' rule therefore gives

$$r_k=P(K=k\mid x,w)=P(w\mid x,K=k).$$

For each seed and each $w$, the [forcing argument](SQUARE_REUSE.md#one-fresh-bit-per-round-is-necessary-and-sufficient) produces an $x$ with $r_k=1$. The selected inputs for distinct seeds are distinct. At such a point the seed is known given $x,w$. Privacy of the complete word then makes the last message independent of the final row even conditional on that seed and history. For every last message of positive probability the final row and column are uniform. Bob's private history depends only on the seed and received messages, with no feedback to Alice. The [classical obstruction](SquareLocal.lean) costs at least $1/9$.

There are at least $N$ such inputs per $w$, all equally likely. This already charges $(2/3)^d/9$, the entire optimum. Thus there is precisely one forcing input per seed per word, each costs exactly $1/9$, and every other history has zero risk. Even without optimality, if the prefix is perfect and the same support and privacy constraints hold, choosing one forcing input per seed per word gives a pointwise lower bound. The mean excess above that bound equals the excess expected loss.

## Why no posterior lies between one half and certainty

Write $q_b=P(M_n=b\mid w)$ for the last-bit probabilities, common to every row string by privacy. At a zero-risk history fix a seed of positive posterior mass. Each last bit must be impossible on some final row conditional on this seed and history. Otherwise selecting a possible Alice answer on each row and a possible Bob answer on each column for that bit would give a perfect classical table. This also covers an unused bit.

For a row excluding bit zero, that seed contributes its entire posterior mass to bit one. Interchange the bits for the other bound. Thus $r_k\le\min(q_0,q_1)\le1/2$.

For $d\ge1$, fix a seed and a word of length $d-1$. Choose a row prefix forcing it. At tick $d$ two distinct rows force the two possible next bits. The third row cannot force either bit because that would give two forcing inputs for the same seed and length-$d$ word. Its two continuation probabilities are strictly between zero and one. Each equals a posterior mass at a nonforcing history by the displayed identity. They sum to one, so both are one half. The preceding inequality forces $q_0=q_1=1/2$ for **both** extensions. This covers every earlier word. For $n=1$ a constant message and the best classical plan attain the optimum, so the qualification matters.

## Can an observer ignore the messages?

In the [original construction](square_parity.py) the vulnerable earlier rows are exactly the strings avoiding row two. Here is a counterexample to treating that fixed set as universal. At each tick cyclically rename the rows so a chosen row becomes the wildcard, undoing the permutation on Bob's returned line. Both players know all previous transmitted bits. On ticks 3, 5, 7 and so on choose the wildcard by reading the previous two bits as a binary integer modulo three. Otherwise keep row two. The rule uses no additional shared seed.

For any fixed original input and proposed message word, the renamings along that path are fixed. The probability of that word equals its probability on the corresponding renamed input in the original protocol, hence remains $2^{-n}$. Uniform independent rows stay uniform after each predictable permutation. The loss count therefore remains optimal.

For a fixed earlier row string, each disjoint bit pair now gives at least a one-quarter chance of hitting the wildcard at its associated tick. The maximum final loss averaged over earlier messages and final questions is

$$\frac19(3/4)^{\max(0,\lfloor(n-2)/2\rfloor)}.$$

Equality follows by avoiding the fixed wildcard and choosing a row of wildcard probability one quarter at every moving tick. Thus a fixed choice of earlier rows can become exponentially less informative than conditioning on the joint history. This is a passive comparison. Giving the referee a live feedback channel would change the experiment.

[Exact replays](test_square_fibers.py) check the [moving construction](square_fibers.py) through five rounds, including two message prefixes with different risk on identical earlier rows. The general arguments above are written proofs.

[Three graph types](SQUARE_PATH.md) exhaust the optimal three-round risk sets under single-row changes. A closed loop, an open path and a disconnected set all attain the same expected loss.
