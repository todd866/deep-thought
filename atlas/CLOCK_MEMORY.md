# How much recurrence does an accurate clock force?

Use the fixed display and stationary sampling assumptions of [Clock starts](CLOCK_STARTS.md).
An event A means a successful start for ages 0 through N with error at most e.
Write w = 2e+1, assume N ≥ w, and set L = N+w. The start rate is p = P(A).
The mean number of unused start slots per L-window is D = w−Lp.

## A whole string of returns

For every nonnegative integer k, Lean proves

    P(A at all of 0, L, 2L, …, kL) ≥ p − kD.

If p is positive, conditional on success now, the probability of missing at
least one of the next k scheduled starts is at most min(1,kD/p). This does
not require independence. Each success covers a full run of readings. The
claim leaves the intervening gaps between runs unconstrained.

Example. For exact readings through age 99, L = 100. If the stationary start
rate is 1000/100001, then D = 1/100001. Given a successful start, the next
100 scheduled starts all succeed with probability at least 90%.

The key step is pathwise. Slide an L-window one step. If a start leaves and
none enters, the new window must contain at least one unused slot. Any first
miss on the schedule after an initial success entails such a loss. Summing
unused slots in the k shifted windows bounds the indicator of this failure.
Stationarity makes their expected sum kD. The proof permits any hidden state
space equipped with a measurable evolution and invariant probability law.

## Sharp example and limits

For e = 0 take a uniform cycle with m copies of the display block 0 through N,
followed by one extra nonzero tick. Exactly m positions start a successful run.
Of these, exactly m−k survive the next k scheduled returns for 0 ≤ k ≤ m.
Hence D = 1/(mL+1) and the bound is attained throughout that range. This
count is a paper argument with finite regression checks. No general claim of
sharpness for positive e is needed.

The endpoint joint probability J(k) is at least the whole-string probability.
If J(k) ≤ p²+δ, Lean gives p(1−p) ≤ kD+δ. If J(k) tends to p² as k grows,
then p is strictly below w/L. This only needs decorrelation of A at multiples
of L. A fully mixing system satisfies that condition.

A hidden sector can still evolve independently. No inference about microscopic
recurrence, the origin of the step order, quantum effects or energy follows.
A start selected by a reset or a biased observer need not obey the bound.
In data, estimate p and joint events under the same stationary sampling law.
Small errors in p are amplified by a factor 1+kL in the lower bound.

Run atlas/check-clock-memory.sh and python3 -B -m unittest atlas.test_clock_memory.
