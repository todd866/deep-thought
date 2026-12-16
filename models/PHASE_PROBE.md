# How accurately must the referee read the phase?

Start the [three reversible rules](PHASE_SIGN.md) A, B and C at the exact zero word. At each tick the experimenter adds a commanded pulse from the $N$ equally spaced turns to the incoming entry. The referee reads only incoming phases. The rule is fixed, the phase origin is calibrated and every trial is retained.

**A single ninth-turn pulse suffices.** Command $(1/9,0,0)$ and read tick three. The possible answers for A, B and C respectively are $2/9,8/9,5/9$ turns. With exact pulses any circular error strictly below $1/6$ is tolerable. At equality a reading of $1/18$ can come from A or B. The nine-level menu that [eliminates the seven-sphere](PHASE_CUTOFFS.md) in the tracking task is optimal for this single measurement. Ability to diagnose a rule and ability to follow a reference are different objectives.

## Exact pulses, bounded reading error

Put $K=N/\gcd(N,3)$. With arbitrary predetermined commands and one reading at any chosen tick, the sharp error threshold for identifying all three rules is

$$\eta < \frac{\lfloor K/3\rfloor}{2K}.$$

The three output differences always lie in the grid of order $K$. Indeed all states are on the $N$-grid and reducing their integer numerators modulo $\gcd(N,3)$ gives identical trajectories. Three distinct positions in a common translated $K$-grid have some adjacent gap of at most $\lfloor K/3\rfloor$ steps. Closed error arcs must be disjoint. If $K<3$ a single reading cannot distinguish all three even without noise.

For commands $p,q,r$ the third incoming values modulo one are

$$A=2p+q+r,\qquad B=-p+q+r,\qquad C=5p-2q+r.$$

Thus $A-B=3p$ and $C-A=3(p-q)$ can be placed independently anywhere on the $K$-grid. Distributing the three gaps as evenly as possible attains the bound for $K\ge3$. Ticks one and two cannot separate A and B. This proves that tick three is the earliest possible single observation and later ticks cannot improve the worst-case error threshold.

For $K=1$ all commands are on thirds and even adaptive measurements cannot identify the rule. For $K=2$ a half-turn pulse followed by zeros gives ordered pairs at ticks two and three of $(1/2,0),(1/2,1/2),(0,1/2)$. Two readings suffice for errors below a quarter turn each. At a quarter turn, even an adaptive sequence of such measurements can be kept ambiguous forever. At each step choose a common midpoint of the possible outputs, which are equal or antipodal for the common command history.

## Inexact commands, one reading at tick three

Let each of the three delivered pulses, including a commanded zero, differ independently in the worst case by up to $\delta$ turns. Let the reading error be at most $\eta$. Both bounds are inclusive. The exact possible arcs have radii $4\delta+\eta,3\delta+\eta,8\delta+\eta$ by the three linear formulas, saturating to the entire circle at half a turn. Each point in an arc is attainable. A robust test exists exactly when

$$\lfloor K(7\delta+2\eta)\rfloor+\lfloor K(11\delta+2\eta)\rfloor+
\lfloor K(12\delta+2\eta)\rfloor+3\le K.$$

Each neighboring pair needs a gap strictly larger than the sum of its radii. Round each required gap up to the next strictly larger integer grid count. If these counts fit, assign spare steps and solve the two independent congruences for the pulses. The [designer](phase_probe.py) assigns spare steps to the smallest clearance. At each assignment the current smallest clearance bounds any allocation that leaves that gap unchanged. To improve the minimum every tied minimum must eventually be raised. This yields an optimal worst clearance. The decoder returns all consistent rules, including a tie or no candidate if appropriate.

For ninths this reduces to $12\delta+2\eta<1/3$. The exact-reading limit is therefore $\delta<1/36$. The [tests](test_phase_probe.py) enumerate both early commands for menus through 15 levels, replay the extremes of all three command errors plus reading error, and check the collision at equality. The third command only shifts the centers together. The inexact-command criterion concerns a single tick-three reading. No optimality over later noisy protocols is assumed.

[Unknown initial state and sensor offset](PHASE_RESET.md) change the worst-case deadline to seven ticks with feedback and nine with a fixed schedule.
