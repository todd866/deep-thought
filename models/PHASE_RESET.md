# Identifying a rule without a reset

In the [three-rule probe](PHASE_PROBE.md) remove two conveniences. The starting register is arbitrary and the readout adds an unknown constant phase. Keep one incoming phase reading per tick. The controller knows its commanded pulses, including their signs and units. The rule and phase offset stay fixed during the test.

For an equally spaced menu of $N$ pulses with $K=N/\gcd(N,3)>1$, **seven ticks with feedback or nine with predetermined commands** are necessary and sufficient for guaranteed exact identification. These are worst-case deadlines from the start of observation. They do not claim the fewest individual samples if the observer can wait. For $K=1$ a start on thirds makes identification impossible at any horizon.

## Remove the offset

Write $y_t$ for the reading, $p_t$ for the command, $z_t=3y_t$, and compute on the circle

$$R_t=y_t-p_t-\sum_{j=1}^4y_{t-j},\qquad t\ge5.$$

For A the residual is the constant $-3\beta$, where $\beta$ is the sensor offset. For B it is $-z_{t-2}$ and for C it is $-z_{t-1}$. Both altered rows sum to one, so the offset cancels for them. With exact readings these tests are sufficient too. For A choose an offset solving the constant equation. For B or C use zero. Invert the first four shifts with the recorded commands to realize the first four readings, then use the residual equations to reproduce the rest.

## Seven ticks with feedback

Use zero for the first four pulses. After four readings choose $p_5$ to move $3(y_1+y_2-2y_3+p_5)$ as far from zero as the menu allows. Under B this quantity equals $z_5-z_4$. After the fifth reading choose $p_6$ to do the same for $3(y_2+y_3+y_4-3y_5+p_6)$, which equals $z_6-z_5$ under C. Two distinct tripled pulse values guarantee a nonzero choice each time. Set $p_7=0$.

If A and B both fit then $R_6=R_7$ forces $z_4=z_5$. If A and C both fit it forces $z_5=z_6$. If B and C both fit, their equations for $R_7$ force $z_5=z_6$. All three collisions are excluded. [PhaseReset](PhaseReset.lean) verifies these implications and the two-choice lemma in an additive commutative group. The sensor model and design of the two pulses are analytical.

For the lower bound prescribe the first four readings as $(a,b,0,0)$ with zero offset. This fixes the first four commands under any causal policy. Invert each candidate shift separately to find a possible initial state. A and B give the same fifth and sixth readings because their changing coefficient multiplies zero both times. Thus the policy also sees the same history when choosing the sixth pulse. No guaranteed decision by six is possible, even with a calibrated readout.

## Nine ticks with a fixed schedule

Choose both $p_7$ and $p_8$ outside thirds, with all other commands zero. Joint agreement through tick nine forces the following equalities.

* A and B require $z_3=\cdots=z_7$. The B update at seven forces $3p_7=0$.
* A and C require $z_4=\cdots=z_8$. The C update at eight forces $3p_8=0$.
* B and C require $z_3=\cdots=z_8$. Again the B update at seven forces $3p_7=0$.

Each implication uses the fact that B and C preserve constant words in the absence of input. Conversely for any fixed schedule through eight, prescribe $(p_6-p_5,-p_6,0,0)$ as the first four readings. A and B both produce zero at five and six, then $p_7,p_7+p_8$. As above the starting states may differ between the two explanations. The schedule is fixed, so the construction can use its future commands.

## Allowing errors

Suppose every reading has additional error at most $\eta$ and every delivered pulse has error at most $\delta$ turn. The [decoder](phase_reset.py) retains A if all pairwise residual differences are at most $2(5\eta+\delta)$, and B or C if the respective corrected residuals have magnitude at most $6\eta+\delta$. The true rule always passes. A sufficient condition for unique adaptive identification is

$$40\eta+7\delta < (K-1)/(2K).$$

Indeed the tripled commands give a uniform $K$-grid, so each targeted distance is at least the right side. If B passes, its tick-five residual places $z_5-z_4$ within $18\eta+3\delta$ of the first target. Likewise if C passes use its tick-six residual for the second target. Simultaneous A and B or A and C force the corresponding difference within $22\eta+4\delta$ of zero by comparing residuals six and seven. Simultaneous B and C force the second difference within $12\eta+2\delta$ of zero using tick seven alone. The strict bound rules out all three. Sharpness of this error allowance is open.

[Tests](test_phase_reset.py) reconstruct matching records, check every binary schedule of length eight, run arbitrary-start examples with constant offsets, and perturb both commands and readings.

[PhaseAmbiguous](PhaseAmbiguous.lean) checks the six- and eight-tick common-record identities in an additive group. [Delayed feedback](PHASE_DELAY.md) gives exact deadlines for every positive sensor-to-control lag.
