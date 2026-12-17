# A quarter turn can hide or reveal alignment

Keep two fresh conditional preparations per cycle with a known directed phase gap d. Allow any fixed sequence of starting angles, independent of measurement noise. After the source fixes that cycle's angle, the readers may delay the first reading by a random number of quarter turns, preserving the gap. The radius R is constant for the run, with R² in {0, 1/2, 1}. Unlike the [repeat strategy](SQUARE_JITTER.md), neither simultaneous copies nor a return to the same phase is needed at d = π/2.

Use the [logical sign law](SQUARE_REPEAT.md) and [rotating preparation](SQUARE_CHORUS.md). At phase θ write (u,v) = R(cos θ, sin θ). Two local options for A,C,D with subsequent pooling are

* X, the product of three X outcomes, with mean h(1+u)/5 for an unknown fixed sign h.
* Y, **minus** the product of Y,Y,X outcomes, with mean (1+v)/5.

## Exact limit with Y alone

Draw a private uniform start shift from the four quarter turns and discard its value. For a pair of Y signs s,t the law is

$$P(s,t)=(5+s)(5+t)/100 + st R² \cos(d)/200.$$

The shifts cancel linear terms and average the coordinate products to R² cos(d)/2. Thus independent shifts give independent identical pairs for every starting path. When cos(d) is nonzero the sample product mean consistently identifies the radius.

For any prior on radii and any finite number of cycles, the best worst-path average success with Y alone equals the best success under this product law. For the upper bound let the source use fresh uniform angles, independent of the radius. Even a history-dependent choice of first delay leaves the angle uniform. The pair law above follows at every step, so keeping delay choices and past history cannot improve on the optimal decision using those pairs. Worst-path success is bounded by this average. The private shift construction attains it. The second time is fixed relative to the first.

At a quarter turn the law is identical for all radii. With equal priors on the three radii even unlimited cycles cannot beat one third in this worst-path game. The [45° ambiguity](SQUARE_JITTER.md) used a restricted arc and a fixed schedule. Here the whole circle is allowed.

## Change the measured coordinate

Keep the random shift. Toss an independent fair coin to measure X then Y or Y then X. Keep W equal to the product in the first order and its negative in the second. Writing primes for the second phase, the expected signed product after averaging orders is

$$h[(1+u)(1+v')-(1+v)(1+u')]/50.$$

The shifts remove the linear terms. The remaining determinant uv'−vu' equals R² sin(d). Thus W is a sign of mean h R² sin(d)/50. In fact a fair choice between opposite starts suffices here. Taking the absolute sample mean handles the unknown fixed sign.

At a quarter turn, the Y-only signal vanishes exactly where the signed product separates radii most strongly. Together the two protocols cover every known gap. The result uses classical processing of local measurements and assumes the readers can coordinate their choices. A fresh independent fair h each cycle would erase the retained W signal.

## Sample cost

At d = π/2, classify 100 times the absolute sample mean by the nearest of 0,1,2 with ties upwards. For 54,000 cycles the [integer certificate](square_lag.py) gives success at least 75.29%, 75.49%, 87.82% respectively. Given h positive, the positive count is binomial with parameter (100 + 2R²)/200. Negating h reflects the count without changing the decision. The [tests](test_square_lag.py) sum over starts, orders and outcomes and check all three bounds with the [rounded mass recurrence](SQUARE_DWELL.md). This sufficient count applies to the stated rule. It gives no lower bound for other readers.

[Coupling the hidden signs on a graph](SQUARE_FRAME.md) makes the shortest detectable correlation depend on its cycles.
