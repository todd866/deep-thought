# Which one-bit phase readings reveal direction?

A reversible map on a $k$-torus has independent uniform readings at **every pair of distinct ticks**. Three one-bit samples suffice to tell forward from reverse with probability **5/8** for $k\ge3$. The same sample times and bit count give only 1/2 if the middle sensor uses the fundamental frequency. This is a calculation about a specified discrete-time model. There is no synchronization mechanism or physical measurement postulate in it.

## Hold the dynamics and the number of bits fixed

Use turns in $\mathbb R/\mathbb Z$. Start with $k$ independent uniform phases. At each tick shift the state left and append

$$x_{i+k}=d+\sum_{j=0}^{k-1}x_{i+j}\pmod1.$$

This affine torus map is invertible. Subtract the retained terms and $d$ to recover the dropped phase. It preserves uniform measure because conditional on all retained phases the appended value is a translation of an independent uniform phase.

For any positive lag smaller than $k$, independence holds by initialization. For every lag at least $k$, the coefficient of $x_{k-1}$ in the later phase is a positive integer by the additive recurrence. A positive integer multiple of a uniform phase is uniform even after conditioning on $x_0$ and all other initial phases except $x_{k-1}$. This proves pair independence at every lag. It does not imply mixing of all orders for these finite observation patterns.

Choose forward or inverse iteration fairly, with a fresh uniform state independent of the choice. In both cases sample at ticks $0,k,k+1$. The sensors return the signs of cosines, with the middle phase multiplied by a positive integer $h$ before thresholding. Write $s(t)=\operatorname{sgn}\cos(2\pi t)$, ignoring null boundaries. The three recorded bits are

$$A=s(x_0),\qquad B=s(hx_k),\qquad C=s(x_{k+1}).$$

The sparse schedule is fixed independently of direction. Applying a different channel to a stored time series before reversing it could disclose the schedule itself.

## The third moment is the whole signal

Successive windows imply $x_{k+1}=2x_k-x_0$. Forward phases therefore have the form $(X,Y,2Y-X)$ for independent uniform $X,Y$. By stationarity the reverse samples have the law of $(x_{k+1},x_1,x_0)$. For $k\ge3$, conditioning on $x_0,x_1$ still leaves $x_k$ uniform because the initial state has at least one additional independent phase. Hence the reverse triple is independent. At $k=2,d=0$ the reversed triple is $(x_0+2x_1,x_1,x_0)$. Evenness of the cosine makes the two bit laws identical by reflecting the first independent phase. Width matters.

The forward bits are fair and pairwise independent. Expanding the three indicators gives

$$P(A=a,B=b,C=c)=\frac{1+abc\,\rho_h}{8},\qquad \rho_h=E[ABC].$$

Reverse probabilities are all $1/8$. With equal priors the best accuracy is $1/2+|\rho_h|/4$. Conditioning on $Y$ gives the endpoint correlation

$$T(2Y)=E[AC\mid Y],\qquad T(u)=1-4\,\mathrm{dist}(u,\mathbb Z).$$

Indeed the two half-circle signs disagree on length twice the distance to the nearest integer. The best middle sign is the sign of $T(2Y)$, exactly $s(2Y)$ away from its zeros. Its correlation is the mean absolute triangle height $1/2$. This maximizes accuracy among balanced binary functions of the middle phase with these endpoint sensors. For $h=1$, shifting $Y$ by half a turn negates the middle sign while preserving both endpoints, so the signal vanishes.

## Harmonic selection and a noise control

All odd $h$ cancel by the same shift. For $h=2m$ put $U=2Y\bmod1$. Then $\rho_h=E[s(mU)T(U)]$. Conditional on $mU=v\bmod1$ the mean triangle height is

$$H_m(v)=\frac1m\sum_{j=0}^{m-1}T((v+j)/m).$$

Even $m$ gives zero by pairing terms half a turn apart. For odd $m$, on $0<v<1/2$ there is one more descending branch than ascending branch, so the derivative is $-4/m^2$. On $1/2<v<1$ it is $4/m^2$. Continuity and zero mean give $H_m=T/m^2$. Consequently

$$\rho_h=\begin{cases}2/h^2 & h\equiv2\bmod4,\\0&\text{otherwise.}\end{cases}$$

Harmonics 1, 2 and 6 give accuracies $1/2,5/8,37/72$. Independent flips of each recorded bit with probability $r$ multiply the third moment by $(1-2r)^3$. With the optimal middle harmonic and $r=0.1$ the best accuracy falls to 56.4%. Common drift or correlated errors require a different calculation.

[Exact polygon integration](phase_direction.py) clips the unit square by all three threshold bands. [Tests](test_phase_direction.py) compare the eight rational areas for harmonics 1 through 14, check pair laws and propagate bit errors. The continuous probability proof is analytical. The [finite clock](SQUARE_HORIZON.md) has a related recurrence but a different observation law.

[Drifting phase references](PHASE_DRIFT.md) show why the three signs tolerate a shared phase shift and how five readings recover a direction signal in a uniformly randomized linear reference.
