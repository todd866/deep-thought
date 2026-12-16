# One feedback bit beats every fixed ten-tick schedule

Keep the [fixed experiment's assumptions and notation](PHASE_COVER.md), except that the ninth pulse can use one bit computed at tick six. The final decoder still sees all ten readings. This policy guarantees identification for every error bound below $E=759/37524$ turn (7.28174 degrees), including the old fixed limit $2/99$ (7.27273 degrees). The improvement is 0.124% relative. This is a lower bound on what feedback can achieve.

## Policy

Set $D=37524$ and $T=-2292/D$. Reduce the following number into $[-1/2,1/2)$.

$$r=y_6-y_2-y_3-y_4+2y_5.$$

Use zero pulses except at ticks 7, 8 and 9, where the pulses are $(21252,31572,z_D)/(3D)$. Choose $z_D=15340$ for $r>T$ and $15588$ otherwise. Write $(x,y,z)$ for three times the pulse triple.

## Why the branch matters

Use the [shifted rows and pair targets](PHASE_COVER.md#the-geometry-seen-by-a-pair-of-rules). Since $36E<1$, the same 16 integer lifts suffice on each branch. [Lean](PhaseAdaptive.lean) checks separating directions for all but one lift on each branch and the two norm calculations below. The argument linking the arithmetic to the records is given here.

Each surviving rule must pass all the facet inequalities for its own projected error box. These imply every directional bound since the facets describe the whole box projection. Each individual coordinate has magnitude at most $18\eta<1/2$, so centering recovers its real value. Denote the projected errors by $W e_i$, reversing the sign of the right residual projection. Under C, $r=h e_C$ for $h=(0,-1,-1,-1,2,1,0,0,0,0)$, because the offset cancels and $6\eta<1/2$. Require C to also satisfy
$|n W e_C-r|\le\|n W-h\|_1\eta$ in the exceptional direction. This uses the same sensor errors twice.

* **High pulse.** The remaining AC lift requires $W(e_C-e_A)=(y-1,z-1)$. For $n=(3,-5)$ the norms of $nW$ and $nW-h$ are both 62. Thus $124E+T=n\cdot(y-1,z-1)\le124\eta+r$, forcing $r>T$.
* **Low pulse.** The remaining BC lift requires $W(e_B-e_C)=(x-1,y-1,z)$. For $n=(-7,2,3)$ the norms are 98 and 94. Thus $192E-T=n\cdot(x-1,y-1,z)\le192\eta-r$, forcing $r<T$.

Both contradict the choice of pulse. The true rule passes every test, so the [decoder](phase_adaptive.py) returns exactly that rule on valid records below the bound.

[Exact replays](test_phase_adaptive.py) give an AB collision at equality on the selected low branch. This makes the bound sharp for this policy. At the old fixed limit, freezing the low pulse permits a BC collision and freezing the high pulse permits an AC collision. Each colliding prefix selects the opposite branch.

The controller receives information before acting. This is a classical sequential game against bounded errors. The no-communication magic square forbids sending information about the current question to the other player. The two advantages have different causes.
