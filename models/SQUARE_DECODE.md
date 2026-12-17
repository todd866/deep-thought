# Hidden cells from two visible readings

In the [nonlinear scatterer](square_bath.py), two consecutive exact visible readings $x,z$ determine the cell $y$ that came in and the cell $w$ that went out. **If the response is globally $1/2$-Lipschitz, every pair $(x,z)$ occurs, the hidden cells come from the fixed point of a contraction with rate $1/\sqrt2$, and the two-sided visible history is a homeomorphic coordinate on the finite-amplitude states.** These are statements about the model map. Nothing here bears on physical realism.

## Hypothesis

$H$ is a real Hilbert space and $A:H→H$ satisfies $A(0)=0$ and $‖A(p)-A(q)‖≤‖p-q‖/2$. This is stronger than the bound $‖A(p)‖≤‖p‖/2$ that defines the gate. The supplied `activation` qualifies: the continued force is $C^1$ with slope in $[-\sqrt2/32,-1/32]$, so the derivative of the response is $I-P-\frac{16}{n}L$, where $P$ projects onto constants and $L$ is a symmetric graph Laplacian with weights in $[1/32,\sqrt2/32]$. That matrix kills constants, and on mean-zero vectors its quadratic form lies between $(1-1/\sqrt2)‖p‖^2$ and $‖p‖^2/2$.

## The pair before the chart

Let $C$ be the chart and $J=C\,\mathrm{swap}\,C^{-1}$ the gate, so one tick is $(z,w)=J(x,y)$. Put $(a,b)=C^{-1}(x,y)$; then $(z,w)=C(b,a)$. With $r=\sqrt{‖a‖^2+‖b‖^2}$, $c=‖a‖/r$, $s=‖b‖/r$ and unit vectors $\hat a,\hat b$, the definition of $C$ gives

$$x=a+(1-c)A(r\hat b),\quad y=\sqrt{r^2-‖x‖^2}\,\hat b,\qquad z=b+(1-s)A(r\hat a),\quad w=\sqrt{r^2-‖z‖^2}\,\hat a.$$

So $(x,z)=Φ(a,b)$ with $Φ=I+D$ and

$$D(a,b)=\big((1-c)A(r\hat b),\,(1-s)A(r\hat a)\big).$$

A term with zero coefficient is zero, whatever its undefined direction, and $D(0,0)=0$. Each component is bounded by its coefficient times $r/2$, so $D$ is continuous also where $a$ or $b$ vanishes. On the quarter circle $1-c≤s$ and $1-s≤c$, hence $(1-c)^2+(1-s)^2≤1$ and

$$‖D(a,b)‖≤r/2,\qquad r/2≤‖Φ(a,b)‖≤3r/2.$$

**Lemma.** $D$ is Lipschitz with constant $1/\sqrt2$.

*Proof.* Join two points by the affine curve $γ(t)$, $0≤t≤1$, of constant speed $ℓ$. If $a≡0$ on it then $D=(A(b),0)$ there, which is $1/2$-Lipschitz; likewise if $b≡0$. Otherwise $a$ and $b$ each vanish at most once. Away from those times $r$, $θ=\arctan(‖b‖/‖a‖)$, $\hat a$ and $\hat b$ are differentiable. Write $p=\dot r$, $q=r\dotθ$, $α=\dot{\hat a}⊥\hat a$ and $β=\dot{\hat b}⊥\hat b$. Differentiating $a=r\cosθ\,\hat a$ and $b=r\sinθ\,\hat b$ splits the velocity into three orthogonal parts: radial, angular and tangent to the two direction spheres. Thus

$$ℓ^2=p^2+q^2+τ^2,\qquad τ^2=r^2c^2‖α‖^2+r^2s^2‖β‖^2.$$

Each component of $D∘γ$ has the form $k\,A(m)$ with $k,m$ differentiable: $(k,m)=(1-c,r\hat b)$ and $(1-s,r\hat a)$. $A$ need not be differentiable, so bound difference quotients. For $h>0$,

$$‖k(t+h)A(m(t+h))-k(t)A(m(t))‖≤\tfrac12|k(t+h)-k(t)|\,‖m(t+h)‖+\tfrac12k(t)\,‖m(t+h)-m(t)‖.$$

Divide by $h$ and let $h↓0$. The first terms tend to $s|q|/2$ and $c|q|/2$, because $|\dot k|$ is $s|q|/r$ or $c|q|/r$ and $‖m‖=r$. As a pair they have norm $|q|/2$. The second terms tend to $\frac12(1-c)\sqrt{p^2+r^2‖β‖^2}$ and $\frac12(1-s)\sqrt{p^2+r^2‖α‖^2}$. By $1-c≤s$, $1-s≤c$ and $(1-c)^2+(1-s)^2≤1$ this pair has norm at most $\frac12\sqrt{p^2+τ^2}$. The triangle inequality for the two pairs of bounds gives the upper speed

$$\limsup_{h↓0}\frac{‖D(γ(t+h))-D(γ(t))‖}{h}≤\frac{|q|+\sqrt{p^2+τ^2}}2≤\frac{ℓ}{\sqrt2}.$$

A continuous curve $f$ with upper speed at most $M$ on an interval moves at most $M$ times its length: for $ε>0$ the set of $u$ with $‖f(u)-f(t_0)‖≤(M+ε)(u-t_0)$ is closed and cannot stop early. $D∘γ$ is continuous on $[0,1]$, so adding the at most three intervals gives $‖D(γ(1))-D(γ(0))‖≤ℓ/\sqrt2$. ∎

The constant is sharp. For $H=ℝ$, $A(p)=p/2$ and $a,b>0$ the derivative of $D$ is $\frac12\begin{pmatrix}c-1&s\\c&s-1\end{pmatrix}$, whose norm tends to $1/\sqrt2$ as $b→0$.

## Decoding one tick

**Theorem 1.** $Φ$ is a homeomorphism of $H×H$ with

$$(1-1/\sqrt2)‖P-Q‖≤‖Φ(P)-Φ(Q)‖≤(1+1/\sqrt2)‖P-Q‖.$$

For all $x,z∈H$ the map $P↦(x,z)-D(P)$ is a contraction. From its fixed point $(a,b)$ the formulas above give the only $y,w$ with $J(x,y)=(z,w)$, and $(y,w)$ depends continuously on $(x,z)$. The iterates from $P_0=(x,z)$ satisfy

$$‖P_k-(a,b)‖≤(1+1/\sqrt2)\,2^{-k/2}‖(x,z)‖,\qquad ‖P_k-(a,b)‖≤(1+\sqrt2)‖P_k-P_{k-1}‖.$$

*Proof.* The Lemma and Banach's fixed point theorem give the fixed point, the bounds on $Φ$ and the error estimates, using $‖P_1-P_0‖=‖D(x,z)‖≤‖(x,z)‖/2$. The fixed point gives $(x,y)=C(a,b)$ and $(z,w)=C(b,a)=J(x,y)$. If also $J(x,y')=(z,w')$, then $C^{-1}(x,y')$ is a fixed point, so it equals $(a,b)$ and $y'=y$, $w'=w$. For continuity, $Φ^{-1}$ is Lipschitz and $C$ is continuous. ∎

The cell is quiet, $y=0$, exactly when $z=A(x)$. Decoding the reversed pair $(z,x)$ returns $(w,y)$, because $J^2=I$.

Two estimates are used below. $C$ preserves pair radius, so $‖y‖,‖w‖≤r≤2‖(x,z)‖$. Also $‖z‖≤r(1+s)/2$ and $‖x‖≤r(1+c)/2$, so $‖y‖^2=r^2-‖x‖^2≥r^2(1-c)(3+c)/4≥r^2s^2/2$. With $r≤‖x‖+‖y‖$ and the mirror argument,

$$‖z‖≤\tfrac12‖x‖+κ‖y‖,\qquad ‖x‖≤\tfrac12‖z‖+κ‖w‖,\qquad κ=(1+\sqrt2)/2.$$

## Two-sided histories

A state is $(x_0,\text{incoming},\text{outgoing})∈𝒮=H⊕ℓ^2(ℕ;H)⊕ℓ^2(ℕ;H)$, with the outgoing queue newest first. Let $x_t$ be the visible reading at tick $t∈ℤ$, and let $y_t$, $w_t$ be the cells consumed and emitted between $t$ and $t+1$, so $(x_{t+1},w_t)=J(x_t,y_t)$. At time zero the incoming queue is $(y_0,y_1,…)$ and the outgoing queue is $(w_{-1},w_{-2},…)$.

**Theorem 2.** The record map $R:𝒮→ℓ^2(ℤ;H)$, $R(S)=(x_t)_{t∈ℤ}$, is a homeomorphism. Its inverse decodes every consecutive pair and stitches: incoming cells $y_t$ for $t≥0$, outgoing cells $w_t$ for $t<0$.

*Proof.* *Tails.* Iterating the two recurrences and applying Young's inequality with the kernel $2^{-j}$ gives, for $T≥0$,

$$\Big(\sum_{t>T}‖x_t‖^2\Big)^{1/2}≤‖x_T‖+2κ\Big(\sum_{t≥T}‖y_t‖^2\Big)^{1/2},\qquad \Big(\sum_{t<-T}‖x_t‖^2\Big)^{1/2}≤‖x_{-T}‖+2κ\Big(\sum_{t<-T}‖w_t‖^2\Big)^{1/2}.$$

With $T=0$ the record is square summable.

*Injective.* By Theorem 1 the record determines every $y_t$ and $w_t$, hence the state.

*Onto.* Given a square-summable record, decode each pair. Then $‖y_t‖^2,‖w_t‖^2≤r_t^2≤4(‖x_t‖^2+‖x_{t+1}‖^2)$, so the stitched state has squared norm at most $9\sum_t‖x_t‖^2$. Its orbit shows the given record. Forwards, $J(x_t,y_t)=(x_{t+1},w_t)$ consumes the incoming cells in order. Backwards, $J(x_{t+1},w_t)=(x_t,y_t)$ consumes the outgoing cells in order.

*Continuity of $R$.* Each $x_t$ is a finite composition of continuous maps of the state. Fix a state and $ε>0$. Choose $T$ so that $‖x_{±T}‖$ and both queue tails beyond $T$ are below $ε$. For nearby states these quantities are below $2ε$, so by the tail estimates each side of the record beyond the window has norm at most $(2+4κ)ε$. Inside the window the readings converge.

*Continuity of $R^{-1}$.* Each $y_t$ and $w_t$ is continuous in $(x_t,x_{t+1})$ by Theorem 1. The queue tails satisfy $\sum_{t≥T}‖y_t‖^2≤8\sum_{t≥T}‖x_t‖^2$ and $\sum_{t<-T}‖w_t‖^2≤8\sum_{t≤-T}‖x_t‖^2$, which are uniformly small near a given record. The same window argument applies. ∎

Since $x_t$ of the advanced state is $x_{t+1}$ of the original, $R$ conjugates one tick to the shift on $ℓ^2(ℤ;H)$, and exchanging the queues to $t↦-t$.

## A continuum of states with identical exact histories

The [original gate](SQUARE_BATH.md) only requires a continuous response fixing zero with $‖A(t)‖≤‖t‖/2$. Under this weaker assumption even a complete exact record can lose information. On the real line take

$$A(t)=-\min\{|t|/2,\max(0,(|t|-\sqrt2)/(\sqrt2-1))\}.$$

For every $1≤u≤1.1$ put $a=b=u$. The first branch of the minimum is inactive since $(\sqrt2 u-\sqrt2)/(\sqrt2-1)≤0.342<\sqrt2 u/2$. Then $x=z=u+(1-1/\sqrt2)A(\sqrt2 u)=1$ and $y=w=\sqrt{2u^2-1}$. Swapping equal coordinates leaves the pair fixed.

Start with visible value one, this single incoming cell, and all remaining cells on both sides zero. Every past tick uses quiet cells in reverse and every tick after the first uses quiet cells forward. Since $A(1)=A(0)=0$, the entire visible history is one at times zero and one and zero elsewhere. Its preimage contains an interval of states with squared budgets ranging from $2$ to $2.42$. This disproves uniqueness under the weaker assumption. The Lipschitz condition above is sufficient, with no claim of necessity.

### Hidden balls of arbitrary dimension

In any nonzero real Hilbert space choose a unit vector $e$. Let $A(t)$ be the metric projection of $(\sqrt2 e-t)/(\sqrt2-1)$ onto the closed ball centered at zero of radius $‖t‖/2$. This continuous response obeys the radial bound. For $‖v-e‖≤1/10$ the projection at $t=\sqrt2 v$ is inactive since the proposed vector has norm at most $0.342$ and the radius exceeds $0.63$. Taking $a=b=v$ now gives $x=z=e$ and

$$y=w=\sqrt{2‖v‖^2-1}\,v/‖v‖.$$

This embeds the entire closed ball of choices into one exact history fibre. The inverse recovers the direction of $v$ from $y$ and its norm as $\sqrt{(1+‖y‖^2)/2}$. With the other cells quiet, the common history outside the pair follows the iterates of $A$ on $e$ in each direction, which decay geometrically. The projection response is deliberately constructed and differs from the phase response.

## Numerical notes

The [decoder](square_decode.py) iterates $P↦(x,z)-D(P)$ from $(x,z)$ in `prechart` until the step is at most eight floating-point spacings at the input norm. This avoids waiting for subnormal components to stop shrinking. `decode` then applies `chart` to $(a,b)$ and $(b,a)$ for $y$ and $w$, and raises if the readings are not reproduced to $10^{-9}$ of their size. `decode_trace` handles a window of readings. `stitch` builds the finite part of the state at a chosen index, and `advance` and `reverse` run it on the line.

The [tests](test_square_decode.py) cover the ambiguous exact history, gate round trips with known cells across scales, arbitrary reading pairs, zero and quiet readings, time reversal, a recycling ring, a stitched window replayed in both directions, the contraction bound on sampled pairs, and rejection of one response exceeding the radial bound. They use the phase response and a non-smooth response that attains the Lipschitz bound.

Everything is floating point. Accuracy is absolute, relative to the size of the reading pair: a hidden cell much smaller than the readings is not recovered to its own relative precision. A finite window fixes only the cells exchanged inside it.

## One score history hides infinitely many independent choices

Keep the actual phase response with equal frequencies and $n≥3$ equally spaced lines $q_i=iπ/n$, indexed from zero. Observe the [average pair payoff](SQUARE_HARMONICS.md) over uniform distinct pairs at each tick. This is the expected score, with no pair labels or individual phase readings.

Write $Fx=-\operatorname{reverse}(x)$. Then $q+Fx$ is a reflection and relabeling of $q+x$, since $q_i+q_{n-1-i}$ is constant. The pair average is unchanged. Choose a mean-zero unit vector $v$ with $Fv≠v$ and a positive square-summable sequence $a_k<π/(4n)$ for $k≥1$. At ticks $2k$ independently choose $a_kv$ or $a_kFv$. Set every other deviation to zero. All phases stay ordered. Theorem 2 realizes every choice as a distinct preparation with exactly the same entire score history.

Even the conserved budget is identical. For each interaction, the paired indices are $i>j$ and $n-1-j>n-1-i$, whose lock separations are in fact **equal**, both $(i-j)π/n$. Their perturbed separations are equal too. The swapped endpoints therefore give exactly the sign in $F$. Thus $AF=FA$, and the chart and unique decoder commute with simultaneous reflection. Each adjacent pair contains at most one pulse, so reflecting that pulse preserves the corresponding incoming norm. At time zero the visible and past queues vanish, proving equality of budgets.

The binary choices form a Cantor set in the space of initial states. Agreement on the first $m$ bits bounds the record distance by twice the square-sum norm of the remaining amplitudes. Compactness and injectivity then give an embedding via Theorem 2. Even fixing the first pulse leaves a Cantor set, so a single global reflection cannot explain the ambiguity. The effect uses exact score averaging and a prepared incoming line. It makes no claim about an isolated quiet system or a sequence of labeled game outcomes.
