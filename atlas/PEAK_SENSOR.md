# The exact cost of replacing an adaptive record with one reading

Let R₀, R₁, … be any sequence of numbers greater than one. At level k
a sensor names one of n possible states. The correct label is Rₖ times
as likely as each particular wrong label. The controller may choose a
weaker ratio, advance one level or stop. Reading and moving each cost
one action. Readings use fresh noise conditional on the state and the
chosen ratio.

For a hard budget B ≥ 1 and any finite n ≥ 2, the least ratio required
of a single symmetric sensor to simulate **every** such adaptive
experiment from level zero is

    H = max over 0 ≤ k < B of Rₖ^(B−k).

Only the first B levels matter. The controller can output any finite
record, including its transcript. For each experiment a decoder uses
the replacement reading and independent randomness to match the
output distribution separately for every hidden state.

## Example

With four actions and ratios 2, 10, 3, 2, the candidate thresholds
are 16, 1,000, 9 and 2. The most demanding experiment can move once,
read three times and report whether all three signs name a designated
label. Even that single yes/no event forces H ≥ 1,000. The same
threshold suffices for every adaptive record.

For three states the replacement sensor needs accuracy 1000/1002.
For 1,001 states it needs 1000/2000. The ratio stays fixed while
the number of ways to be wrong changes.

## Proof

[Lean](PeakSensor.lean) bounds the required ratio recursively by the
larger of the next level's bound and the current ratio times the
remaining bound. The key step tracks both pairwise likelihood ratios
and the sum of the likelihoods over all states for each output. The
sum controls nonnegativity in the [decoder](MANY_SIGNS.md). Both
bounds survive summing over the branches of an adaptive strategy.

The sharpness proof follows a maximising branch, retaining one event
where every reading agrees with the same label. The closed form follows
because any product along a path is bounded by spending every available
reading at the strongest level visited, omitting later moves.

The formula prices exact statistical simulation. It does not claim
that the maximising block gives best average classification accuracy,
or that a physical device with ratio H is available. A particular
hierarchy of oscillators must separately justify its sensor model.

Run `sh atlas/check-peak-sensor.sh` and
`sh atlas/check-tests.sh -p test_peak_sensor.py`.
