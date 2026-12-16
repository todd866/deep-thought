# How long can the controller wait for a reading?

Keep the [three phase rules with unknown start and constant sensor offset](PHASE_RESET.md). Observations and pulses are exact. The pulse at tick $t$ can use the record through tick $t-D$, with positive integer lag $D$. Thus $D=1$ means normal feedback. The final referee sees the complete record at the decision deadline. The latency restriction applies only to control.

Assume zero is an available command and at least one command $p$ has $3p\ne0$ modulo one. Otherwise a start on thirds keeps the three rules indistinguishable. The table gives the **earliest worst-case decision tick** for deterministic control.

| Lag | Some command has $6p\ne0$ | Every command has $6p=0$ |
|---|---:|---:|
| 1 or 2 | 7 | 7 |
| 3 | 8 | 8 |
| 4 | 8 | 9 |
| 5 or more | 9 | 9 |

The two-command menus $\{0,1/4\}$ and $\{0,1/2\}$ differ only at lag four. The first can decide at eight and the second needs nine. All upper bounds use at most two distinct pulse values. For a regular menu of size $N$, the right column applies to 2 and 6, while 1 and 3 admit no guaranteed decision.

## Upper bounds

Let $z_t=3y_t$ for readings $y_t$ and $g_t=3p_t$ for commands $p_t$. All equalities are modulo a turn. Write $a,b,c,d$ for $z_1,\ldots,z_4$. The [residual equations](PHASE_RESET.md#remove-the-offset) imply the following constraints on any common transcript through tick $T$.

* A and B require $z_3=\cdots=z_{T-2}$.
* A and C require $z_4=\cdots=z_{T-1}$.
* B and C require $z_3=\cdots=z_{T-1}$.

At lag one or two choose $g_5$ to make $a+b-2c+g_5\ne0$ and $g_6$ to make $b+c-2d+g_6\ne0$. Use zero elsewhere. The first test rules out A and B through seven because B with $c=d=z_5$ requires that expression to vanish. The second excludes either remaining pair because C with $d=z_5=z_6$ requires its expression to vanish. The controller never needs the most recent reading.

For a decision at eight, set $p_7=0$. A and B require $c=d=z_5=z_6$. A and C require $d=z_5=z_6=z_7$, and the C update at seven then gives $c=d$. B and C also require all those equalities. Thus every ambiguous pair would force

$$a+b-2c+g_5=0,\qquad b-c+g_6=0.$$

Take $p_5=0$. With lag three choose $g_6$ after seeing $b,c$ to break the second equation. With lag four the controller sees only $a,b$. Eliminate $c$ to get $a-b=2g_6$. A choice between zero and a pulse with $6p\ne0$ breaks that equation. The [nine-tick fixed schedule](PHASE_RESET.md#nine-ticks-with-a-fixed-schedule) covers every remaining case.

## Matching lower bounds

Any prescribed first four readings can be realized by inverting the shifts separately for each rule. The readings determine their own earlier commands by causality. Choose B with zero offset and A with offset $y_3$. Their subsequent readings continue to agree for as long as the B history has $z_{t-2}=c$, since both residuals are then $-c$.

* Through six, take $y_3=y_4=0$ as in the original lower bound.
* With lag at least three, choose $y_1,y_2$ freely. They determine $p_5$. Choose $c=d$ solving $2c=a+b+g_5$ and lift them to readings. B gives $z_5=c$, so the first seven readings coincide.
* With lag at least five, $y_1$ already determines both $p_5$ and $p_6$. Choose $b=a+g_5-2g_6$ and $c=d=b+g_6$. Both displayed equations hold. B gives $z_5=z_6=c$, allowing agreement through eight.
* At lag four with $2g_6=0$ for every available choice, $y_1$ determines $p_5$. Choose $b=a+g_5$ and lift it to $y_2$. This determines $p_6$. Set $c=d=b+g_6$ as before. The same eight-tick ambiguity follows.

[Implementation](phase_delay.py) and [tests](test_phase_delay.py) replay both explanations with explicit starts and offsets. The adversarial construction accepts a deterministic policy, recomputes its commands from each visible prefix and checks identical readings. The discontinuous choices here exploit exact equality. The earlier noisy bound used a different policy and does not establish noise tolerance for this table.

[PhaseDelay](PhaseDelay.lean) checks the elimination identity, its converse, and the two quantifier orders used for the late and binary lower bounds. The reduction from the observed dynamics and the optimality table are analytical.

[Sharp error threshold](PHASE_NOISE.md) gives a different controller and a matching impossibility construction at lag four with an eight-tick deadline.
