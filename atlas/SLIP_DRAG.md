# Information in the route between identical endpoints

Fix the same start and the same [alternating target](SLIP_SPACING.md)
for every message. Each phase must move by a signed third of a turn
modulo one. All local comparisons xᵢ − 2xᵢ₊₁ return to their initial values.

At a particular ratio of two drag coefficients, arbitrarily many
different messages can be carried by minimum-cost motions between those
endpoints. One simultaneous snapshot halfway through the motion recovers
one bit per two sites. Neither endpoint reveals which message was sent.

## The additional physical assumption

Use unit duration and continuous unwrapped phases. On a time step of
length h charge each site

    [a (change of phase)² + b (change of unwrapped comparison)²] / h.

Here a,b are nonnegative. This models linear viscous drag for each phase
and for each relative motion in the chosen coordinates. The coefficient
ratio depends on that normalisation. The comparison uses a factor of two.
No such drag law follows from topology alone.

Budget requires the sum over the first n sites to fit a bound for every
finite time partition. Repeated times contribute zero. A single step
gives the endpoint lower bound a Tᵢ² + b Wᵢ² in terms of net phase turns
and link windings. Constant velocities attain it on every partition.

## Two competing routes

| Route | Phase travel magnitudes | Absolute link windings | Mean cost |
|---|---|---|---|
| Short rotations | 1/3 throughout | 1 throughout | a/9 + b |
| Alternating long and short | 2/3, 1/3 | 0, 1 | 5a/18 + b/2 |

The smaller rate is optimal. For any fixed continuous motion, any
strictly smaller per-site budget fails on all sufficiently long prefixes.
The first route attains its rate for every prefix, the second on even
prefixes. The finite bound includes the endpoint correction in
SlipDrag.finite. This argument allows competitors with arbitrary schedules.

The key inequality is 3 Tᵢ² + Wᵢ² ≥ 4/3. A winding of zero forces phase
travel of at least 2/3. Otherwise the integer winding costs at least
one squared turn and the phase travels at least 1/3. Combining this with
the winding bound gives the two rates. For a > 3b the first route wins,
and for a < 3b the second wins, among the two displayed routes.

## A code at a = 3b with b positive

Let a short move be the prescribed signed third and a long move be
twice that amount in the opposite direction. They end at the same phase.
For these straight routes the extra site cost over the all-short route is

    (a/3 − b) · [long here] + 4b · [long here and next].

At equality every pattern without neighbouring long moves is optimal
on every prefix. In this binary family the condition is also necessary.
Use short moves on odd indices. Independently on each even index, choose
long for one and short for zero. The corresponding even link at the
midpoint differs from its initial value by zero for one and a half turn
for zero. Lean proves this for arbitrary infinite binary sequences.

The motion has a positive baseline cost of 4b/3 per site. The model
charges no extra drag for the selected message. It excludes the cost of
selecting, synchronising, reading or retaining the message. It assumes
the route was chosen and gives no mechanism for spontaneous code formation.
The infinite-chain statement concerns cost per site, with finite messages
implemented by extending the remaining bits by zeros.

## Checks

Run atlas/check-slip-drag.sh for 14 Lean theorems and the axiom audit.
The independent Python test checks all 1,024 ten-bit messages. It also
enumerates every competitive lift of a six-site periodic ring at five
coefficient choices. For b positive it found one minimising winding
assignment above the crossover, 18 at equality and two below. The ring
count is a separate finite calculation.
