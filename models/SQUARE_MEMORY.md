# Two banks can separate what an arbitrarily long history hides

Repeat the [first-return experiment](SQUARE_DIRECTION.md) with two slots, ticks 0, 1, 2, two equally weighted modes of lengths $1/2$, and return displacement $S/10$ turns. Here $S=\pm1$ is a hidden direction constant within a run. Reset phases and targets independently across runs, independently of the direction process. Write $x,y\in[0,3/5)$ for the two magnitudes, $m=(x+y)/2$ and $r=(x^2+y^2)/2$. Each subinterval is longer than the displacement.

Let $Y$ indicate the word 101. Put $\mu=3/80$ and $A=m/80$. The earlier crossing calculation gives

$$E[Y\mid S]=\mu+AS,\qquad P(111\mid S)=(1-r)/16-1/40.$$

For 111 the second hit changes the target back to its initial sign. With lengths $a,b=(1\pm x)/4$ the two orientations give $[(a-1/10)b+(b-1/10)a]/2$. Average over the modes. The second probability measures $r$ without knowing the direction.

## When persistence is enough

With a fair stationary two-state Markov direction and $E[S_{t+1}\mid S_t]=\rho S_t$, the lag-$k$ covariance of $Y$ is $C_k=A^2\rho^k$ for $k\ge1$. Conditional independence between runs gives the first factor and iterating the transition gives the second. For $A>0$ and $\rho\ne0$, $\rho=C_2/C_1$ and $A^2=C_1^2/C_2$. With a fair independent redraw the covariances vanish. These are population laws. At $\rho=1$ a single long sequence in one frozen direction need not reproduce ensemble averages.

## When even all the words fail

Consider preparations P with $(x,y)=(0.3,0.4)$ and Q with $(0.5,0)$. They agree on $r$. Their amplitudes are $7/1600$ and $5/1600$. For every word $w$ and direction $s$ the full conditional laws satisfy

$$P(w\mid s)=B_w+7sD_w/1600,\qquad Q(w\mid s)=B_w+5sD_w/1600.$$

| Word | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $640B_w$ | 317 | 48 | 88 | 27 | 101 | 24 | 16 | 19 |
| $D_w$ | 0 | 0 | 1 | −1 | −1 | 1 | 0 | 0 |

The [interval integrator](square_direction.py) partitions the initial phase circles at every translated detector boundary. Summing the areas of cells giving each word yields the table.

Give Q any direction process $S_t$. Give P the process $S_t F_t$ with independent signs $F_t$ that flip with probability $1/7$, independent of everything else. Since $E[F_t]=5/7$, averaging each conditional P law gives exactly the Q law. Conditional on the entire base sequence the independent factors multiply. **Every finite joint word law agrees**, even for persistent base directions. This construction changes the hidden process along with the preparation. A restriction such as a known Markov model can exclude the alternative.

## A matched pair breaks the ambiguity

Run two independently initialised banks with the same preparation and the same realised direction within a run. Let $Y_1,Y_2$ be their 101 indicators. Conditional independence gives

$$E[(Y_1-\mu)(Y_2-\mu)\mid S]=A^2.$$

The right side is constant, even for biased directions. The calculation requires centring at the calibrated $\mu$ even if the marginal mean differs. The paired statistic differs by $3/320000$ between P and Q. Sharing the base direction but independently flipping its sign at each bank would restore the counterexample. The common realised direction is a substantive experimental assumption.

More generally $m^2=80^2 A^2$ and the 111 probability gives $r$. The roots of

$$T^2-2rT+(2m^2-r)^2$$

are $x^2,y^2$ since $xy=2m^2-r$. Thus paired three-tick laws identify the unordered magnitudes without a model for persistence across runs. The result needs the specified common displacement magnitude and independent conditional initialisations. It is a model prediction with no hardware data.

[Decoder](square_memory.py) and [exact tests](test_square_memory.py) check the channel equality on all eight words, positive and negative persistence, the common-direction control and the polynomial on sixteen preparations.

[The network extension](SQUARE_NETWORK.md) permits unequal and varying drift speeds. An odd cycle of pair measurements fixes the otherwise undetermined scale.
