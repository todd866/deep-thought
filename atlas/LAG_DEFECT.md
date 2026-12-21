# When two steps certify every later visible forecast

Take a finite Markov system with strictly positive equilibrium weights w.
Let K act on observables by conditional expectation one step ahead.
A registration r maps each hidden state x to a visible label. Fit the
visible transition matrix Q to the equilibrium frequencies of successive
label pairs. In Lean, Fit states agreement of all weighted one-step
cross moments, equivalently agreement on every pair of label indicators.

Suppose the microscopic transitions satisfy detailed balance,
w(x) K(x,y) = w(y) K(y,x). For a visible quantity f, compare its actual
lag-two autocorrelation to the prediction obtained by applying Q twice.
Lean proves the following identity, with uncentred moments.

    actual − predicted = Σₓ w(x) [K(f ∘ r)(x) − (Qf)(r(x))]²

The right side measures hidden variation in the one-step forecast.
Detailed balance moves one K to the other side of the weighted inner
product. The one-step fit cancels the cross term. Each state's weighted
squared error is bounded by the gap, so rare states may still carry
large errors when agreement is approximate.

## Exact test

For each visible label z take f to be its indicator. The left side then
compares the joint probability of seeing z now and two steps later to
the fitted prediction. If every gap vanishes, positivity makes every
statewise error zero. All hidden states with the same label therefore
give the same next-label distribution. This is strong lumpability.
The theorem allSteps proves equality of forecasts at every horizon
from each individual hidden starting state.

## Invertible motion can evade the test

Rotate three initially independent fair bits and observe the first.
The rotation has an exact inverse. It violates ordinary detailed balance.
The observed label pairs at lags one and two match independent fair
resampling. At lag three the original bit returns. The probability of
seeing true at both endpoints is 1/2 versus 1/4.

Thus a reversible trajectory and a detailed-balanced stochastic model
give different guarantees. The argument concerns exact finite-state
statistics. It cannot rule out hidden dynamics irrelevant to the
chosen observations. The algebra assumes Fit and detailed balance
directly and does not require stochastic normalisation for the identity.

[Thirteen Lean theorems](LagDefect.lean) · Run `atlas/check-lag-defect.sh`.
See `identity`, `stateBound`, `allSteps`, `fitTwo` and `returnsThree`.
Related [one-bit example](PARITY_MOTION.md).
