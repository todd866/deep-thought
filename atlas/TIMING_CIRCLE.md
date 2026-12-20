# When one number loses a whole phase

The [binary timing code](TIMING_SUM.md) admits an exact continuous scalar
readout. Change the set of allowed modulations to a circle. Even perfect
precision now leaves a worst-case ambiguity.

For each pair j choose a real amplitude aⱼ and a unit complex number zⱼ.
Write the two normalised ramps as the real and imaginary parts of

    pⱼ(t) = (1+i)t + aⱼ zⱼ min(t,1−t).

Both coordinates start at 0 and end at 1. The pair's quadratic action is
2 + aⱼ² for every direction. This is the maximum over time partitions,
attained by splitting at the midpoint. The statement holds pair by pair.
A finite total across infinitely many pairs requires appropriate weights.

When every amplitude is nonzero the trajectory family contains a closed
copy of the countable product of circles, with the pointwise topology.
The midpoint of each pair recovers its direction.

## Exact worst-case error

Fix any pair and every other phase. Give an encoder the whole trajectory
and require only that its single real output varies continuously with
the phases. Its value at z minus its value at −z changes sign between
antipodes. Somewhere that difference vanishes.

The two matching inputs have midpoints |aⱼ| apart. Any decoder, even a
discontinuous one, must miss at least one by |aⱼ|/2 in Euclidean distance.
Always returning the centre (1+i)/2 attains that bound. The estimate concerns
one selected pair and worst-case error. It says nothing about average error.

## One changing sensor

Subtract the straight ramps and read the first residual plus t times the
second. From samples e at 1/3 and l at 2/3, recover the two components
of aⱼ zⱼ as 3(2e−l) and 9(l−e). Two noiseless scalar samples suffice per
pair. This uses a known time parameter and a changing measurement direction.

[Lean](TimingCircle.lean) proves the embedding, action, collision, matching
error bounds and two-sample identifiability. Run `sh atlas/check-timing-circle.sh`
and `python3 -B -m unittest atlas.test_timing_circle`.
