# How many readings reveal the order?

For the [additive clock](CLOCK_GAME.md) on $q$ symbols, the first $2k$ consecutive readings contain all the information about direction obtainable from a single noiseless run. At four symbols, two readings at any lag are useless for direction, but three well-placed readings suffice for 75% accuracy. The [continuous phase version](PHASE_DIRECTION.md) separates the sample budget from the sensor harmonic.

## A finite horizon

Take a known offset $d$, uniform initial $k$-word and recurrence $x_{i+k}=d+\sum_{j<k}x_{i+j}$ modulo $q$. A fair coin determines whether the observer receives a forward or reversed block of length $k+m$. Each orientation has $q^k$ equally likely records, since the state update is bijective and the first $k$ readings determine the rest.

Write $Q=q/\gcd(q,2)$. A forward block also runs backward if and only if $2x_i=2x_{i+k}$ for all $0\le i<m$. Indeed both endpoint equations use the same interior sum and offset. Equality after doubling is equality modulo $Q$.

Subtract successive forward equations to get

$$x_{i+k+1}=2x_{i+k}-x_i.$$

Each successful reverse check therefore leaves $x_{i+k+1}=x_{i+k}\pmod Q$. By induction the checks hold exactly when $x_0,\ldots,x_{m-1}$ all equal $x_k$ modulo $Q$. Once $m=k$ this condition forces every future value to have the same residue. No later observation can break that tie.

For $m<k$, at least one free initial symbol keeps $x_k$ uniform modulo $Q$ after fixing the first $m$ symbols. For $m\ge k$, all $k$ initial residues must equal a common $a$ satisfying $(k-1)a=-d\bmod Q$. With $g=\gcd(k-1,Q)$, the overlap fraction is therefore

$$L_m=\begin{cases}
Q^{-m} & m<k,\\
g/Q^k & m\ge k,\quad g\mid d,\\
0 & m\ge k,\quad g\nmid d.
\end{cases}$$

Optimal direction accuracy is $1-L_m/2$. For four symbols at width three the first three cards give no information, four give 75%, five give 87.5%. The sixth gives perfect identification for odd offset and no improvement for even offset. An independent restart is a different experiment.

## What a sparse observer can see

Assume $q=4$, $k\ge2$. Modulo two the recurrence gives $x_{i+k+1}=x_i$. Substitution into the recurrence modulo four then gives $x_{i+2(k+1)}=x_i$. This is a period bound and need not be the minimal period.

For a pair, stationarity and periodicity reduce the lag up to exchanging endpoints to $0$ through $k+1$. Lag zero gives identical entries. Lags below $k$ and positive give independent cards. At $k$ at least one other independent card keeps the sum uniform. At $k+1$, the conditional law given $x_0$ is uniform on the two cards of matching parity since $x_{k+1}=2x_k-x_0$. All these pair laws are symmetric.

Now read ticks $0,k,k+1$ in the displayed order. The forward triple $(a,b,c)$ always satisfies $a+c=2b$ and each such triple has mass $1/16$. In reverse the triple is $(x_{k+1},x_1,x_0)$. For $k\ge3$ the first and last entries have matching parity and the middle is independent. The reverse law is uniform on 32 triples including the 16 forward ones. At $k=2$, reverse triples satisfy $a=c+2b+2d$, with 16 equally likely choices. Exactly half also satisfy the forward test, those with $2(c+d)=0$. In either case the overlap is half, giving 75% accuracy. This samples one tick beyond the $k+1$ block used for the missing-entry result.

[The calculator](square_horizon.py) evaluates the formula. [Exhaustive checks](test_square_horizon.py) compare reversed word counts at alphabet sizes two through nine and check periods, pairs and three-sample laws for four symbols through width five. The enumeration does not assume the overlap formula.

[SquareHorizon](SquareHorizon.lean) checks the endpoint reversal criterion and proves that passing the first $k$ reverse checks forces all future checks to pass, assuming the doubled sliding recurrence on an additive commutative group. The count of ambiguous initial words and the direction probabilities above are analytical.
