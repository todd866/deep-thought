# How long can the same reference hide a message?

The [single-round clue](SQUARE_ADVICE.md) can be independent of both questions and both answers. Repeating the experiment with the same hidden rotation changes the result. There is also a sharp bound for **all** perfect one-way binary protocols in the following model.

## Conditions

Play $n$ rounds. Alice learns just the current and earlier rows and Bob the current and earlier columns. Before answering each round Alice sends exactly one bit. No other communication or public feedback occurs until the end. Include all shared randomness in a discrete seed $K$ independent of the questions. The players can keep arbitrary local memory and independent private random tapes. The referee chooses all rows and columns independently and uniformly. Every answer is parity legal.

Perfect play means winning every round with probability one. Perfect message privacy means the law of the entire transmitted word is the same for all row strings. This is weaker than requiring the word to be independent of answers too.

## One fresh bit per round is necessary and sufficient

For every seed value $k$ of positive probability,

$$\Pr[K=k]\le 2^{-n}.$$

To see this, fix $k$, a past message prefix and one proposed next bit. Bob's current column replies, including any randomization from his history, have a distribution depending only on these fixed data and his column. The one-way restriction matters here. Conditional on the seed and prefix, Bob's private history is independent of Alice's. If all three current rows could produce this bit, choose one possible legal Alice answer for each row. For each column choose one possible Bob answer. Every crossing must agree by perfect play and independence. This contradicts [the parity obstruction](SquareLocal.lean).

Thus some row excludes that bit. Since the alphabet is binary, choosing that row forces the opposite bit. For **any** desired word, build a row string successively excluding each undesired bit. The forced prefix occurs with certainty conditional on $k$. For this row string the desired word therefore has probability at least $\Pr[K=k]$ after averaging over seeds. Privacy makes this true under the same message law for all $2^n$ words. Sum the probabilities.

In particular the min-entropy and Shannon entropy of the seed are both at least $n$ bits. A deterministic reversible update of a finite seed cannot evade this bound. With $N$ possible seeds, at most $\lfloor\log_2 N\rfloor$ rounds can have both guarantees. If every conditional word law is within total variation $\epsilon$ of one common law, the same proof gives $\Pr[K=k]\le 2^{-n}+\epsilon$ under perfect play.

For equality, use the [fixed special-column plan](SQUARE_ADVICE.md#the-least-likely-row) with sacrifice restricted to rows zero and one. On those rows name the opposite row. On row two toss a private fair coin. XOR each name with a separate uniform shared bit and have Bob undo the XOR. The entire word is uniform for every input string and the sacrifice never hits. This uses exactly $n$ shared bits for perfect play and message privacy. Fresh independent even masks additionally reproduce the ideal answer distribution. We make no minimality claim for this extra randomness.

## Noisy games and information visible in a long record

For mean success $s\ge8/9$, let $R_2(s)$ be the [binary single-round cost](SQUARE_ADVICE.md). Write $X$ for the row string and $M$ for the message word. Then

$$H(K)+I(X;M)\ \ge\ I(X;M\mid K)\ \ge\ n R_2(s).$$

The first inequality follows by adjoining $K$ to the message. For the second, expand conditional information in row order. In term $t$, discard future messages. Earlier messages are independent of the fresh row given the seed and earlier rows. Condition on the seed, earlier rows and earlier messages. The resulting current problem has a uniform row, independent uniform column and one binary message. Apply the single-round inequality and average by convexity, extending the cost by zero below $8/9$. At 98.30% mean success, exact message privacy costs at least 0.40685 shared bits per round to five decimals. At perfect play this entropy argument gives only two thirds of a bit. The forcing argument is stronger.

## Two tests for reuse

* Keep the same uniform rotation in the original binary channel and draw fresh local coins. Put $d=9s-8$. Given a row, the three conditional probabilities of sending zero are $(1-d)/2,(1+d)/2,1/2$ in cyclic order. Averaging the product for two rounds gives message agreement $1/2+d^2/3$ for equal rows and $1/2-d^2/6$ for distinct rows. At perfect play these are $5/6$ and $1/3$. Fresh independent rotations give $1/2$ in either case.
* Reuse the same XOR bit in the equality construction. On rows zero and one the XOR of any two messages reveals the XOR of those rows. Two input strings differing only on the first of at least two such rows can have disjoint word laws, even though every single symbol is fair.

The [exact implementation](square_reuse.py) and [replay tests](test_square_reuse.py) check both signatures and the masked construction against the ideal projectors. The general bounds above are mathematical arguments. They concern classical communication with a private shared reference and do not infer a hidden message in a quantum experiment.

[Allowing losses](SQUARE_PARITY.md) gives a sharp extension. With half as many possible shared states and exact message privacy, the minimum expected number of losses is $(2/3)^n/6$. A single parity constraint and a last-round correction attain it.

[Two rigid phase readers](SQUARE_ROTORS.md) have enough total records for eight rounds, yet fail the seventh-round atom bound when sampling starts on round one. Starting a single sample earlier makes eight private rounds attainable.
