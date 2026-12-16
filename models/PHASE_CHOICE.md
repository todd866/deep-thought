# A controller can capture a lock without selecting the code

At width four, an exact phase-error controller can drive every starting register to the [243 locked states](PHASE_CLOSURE.md). With independent uniform initialization it can put at most **one third** of starts into the intended 81 words on thirds of a turn. One extra three-valued absolute sensor raises that fraction to one. This is a capacity result for a particular observation channel. The controller is given the target alphabet.

The [uncontrolled register](PHASE_BASIN.md) almost surely fails to converge to the locked set. Here we change the dynamics by allowing additive control at the incoming coordinate. The controller receives exact real-valued phase information and can switch discontinuously. It does not work from the previously binned ternary match record.

## What the controller sees

Set the physical offset to zero. Write $A$ for the invertible update that shifts a $k$-word left and appends its sum modulo one. Set $m=k-1$, $k\ge3$. The error register is the homomorphism

$$Q=m(A^k-I),\qquad Q(x)_i=m(x_{i+k}-x_i),\quad 0\le i<k.$$

Here $x_t$ is the unforced stream. The observation $Q$ commutes with $A$. Its kernel $K$ consists of the words with $m x_i=m x_0$ and $m^2x_0=0$. The intended code $T$ consists of words with every $m x_i=0$. Both are invariant under $A$. There are $m^{k+1}$ elements in $K$, $m^k$ in $T$, and $m$ translates of $T$ in $K$.

A controller can reconstruct $Q(x)$ without pausing the clock. Listen to the $k$ overlapping drift-cancelled sums ending at ticks $k+1$ through $2k$. This gives the original $Q(x)$. Advance the error register by $2k$ free steps to obtain the current observation. The observer is given only the sums. Giving it the unprocessed absolute phases changes the problem.

## A four-step controller at width four

For any measured word $e$, choose representatives in $[0,1)$ and put

$$\delta_i=e_i/m,\quad b_i=\sum_{j<i}\delta_j-\delta_i,\quad S=-\sum_i b_i/m,\quad r_i=S+b_i.$$

Reduce the resulting phases modulo one. Their sum is $S$ modulo one. Starting from $r$, the free sum before step $i$ is $S+\sum_{j<i}\delta_j$ by induction, so the incoming phase exceeds the dropped phase by $\delta_i$. Thus $Q(r)=e$. The true state is $r+h$ for some unknown $h\in K$.

At step $i=0,\ldots,k-1$ add pulse $-\sum_{j=i}^{k-1}r_j$ to the incoming phase. This sends the representative to zero by appending a zero at each step. The actual terminal state is $A^k h$, which is locked. Turn the controller off. The lock persists. With this actuator fewer than $k$ consecutive steps from the start of control cannot work for every input, since at least one untouched input phase remains in the register. The observation delay is additional.

## Why more error measurements cannot choose the alphabet

Take two starts differing by $h\in K$. The initial observations agree. A policy using any memory of these observations emits the same pulses, so the difference after $n$ steps is $A^n h\in K$. This also holds for a randomized controller after fixing the same independent random tape. Even a stopping rule based on the common observations stops at the same time within each class.

Each set of indistinguishable starts is mapped bijectively onto a translate of $K$. It either misses $T$ or meets it in exactly $|T|$ points. Uniform initialization assigns equal conditional weight to these starts by translation invariance. Equivalently, add a uniform independent $h\in K$ to the initial register without changing its law, and count successes pointwise in $h$.

With $L$ possible additional messages, at most $L|T|$ starts per class can hit $T$. Each fixed message leaves a controller with the same indistinguishability bound. Targeting one prescribed terminal word instead requires at least $|K|$ messages for a fixed deadline and is possible by communicating the entire hidden index.

## One extra symbol suffices

Place a calibrated sensor on the first phase at the start of control. Its output is

$$P(x_0)=\lfloor m^2 x_0\rfloor\bmod m.$$

The controller can compute $j=P(x_0)-P(r_0)\bmod m$. Since $m^2(x_0-r_0)$ is integral, this equals $m^2 h_0\bmod m$. Add $j/m^2$ to each component of the representative before computing the pulses. The hidden remainder is now in $T$, so the same procedure selects the intended alphabet. This sensor needs an absolute reference accurate enough to resolve its bins. The extra symbol describes the alphabet translate and does not identify an individual codeword.

## A topological obstruction to robust capture

Let $F$ be the terminal state at a fixed deadline $n$ under an error-only policy, and suppose $F$ is continuous. **Some input must end with at least one error coordinate exactly half a turn from zero.**

Otherwise each coordinate of $QF$ has a continuous representative in $(-1/2,1/2)$. Apply the same linear formula for $r$ to these centered representatives. This gives a continuous lift $R$ of $QF$, depending only on $QF$. The continuous difference $F-R$ takes values in finite $K$ and is constant because the starting torus is connected. Yet $QF(x+h)=QF(x)$ and $F(x+h)-F(x)=A^nh\ne0$ for nonzero $h\in K$. This is impossible. The explicit section evades the obstruction by making a branch choice at a cut. A switch may exchange distant locked representatives when the measured error changes only slightly.

## Where the information goes

Retain the exact pulse sequence and the final state. Reverse each shift by subtracting the sum of the retained coordinates and the pulse from the appended phase. This recovers every starting register. A reversible implementation must account for this information or an equivalent record. A countable collection of finite pulse sequences cannot capture a uniform continuous start exactly with positive probability. For each fixed sequence the terminal map is bijective and only finitely many inputs reach $K$. The construction supplies an active capture mechanism under ideal control. It does not explain the origin of the controller, a spontaneous preference for three phases, or an energetic cost.

[Implementation](phase_choice.py) · [Exact tests](test_phase_choice.py). The tests enumerate complete classes through width four, reverse the pulses, check the absolute probe, model the free observation delay, and exercise a discontinuity at the cut. The topology and uniform-measure arguments are analytical.

[Finite pulse menus](PHASE_GRID.md) give an exact checkpoint error bound, a counterexample between checkpoints and a calibrated controller for staying near the intended alphabet.

[PhaseChoice](PhaseChoice.lean) checks that equal observations persist for seeds differing by an element of a forward-invariant observation kernel, given equal controller memory. With injective free evolution, the number of successful indistinguishable seeds is at most the product of label count and target count. The capture lemma assumes a right inverse for the observation map.
