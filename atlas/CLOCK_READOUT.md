# Reading the phase without seeing the successful starts

A clock may meet its tolerance bound while its raw display sequence is aperiodic.
How much of the display does a passive observer need to recover the exact
phase of the [start pattern](CLOCK_CLUSTER.md)?

For tolerance e set w = 2e+1. Suppose N > w and the stationary start
probability attains w/(N+w). Once the repeating runs begin, **w consecutive
readings always suffice, and w−1 can fail**. The observer knows e and N
and sees each reading without additional noise. They need neither a reset
nor an indication of which starts will succeed.

## Decoder

Number phases from the first successful start in a run. Put L = N+w.
Clip each reading to the interval [e,N−e] and subtract e. At phase j
the result is forced to be

    min(N−2e, max(0, j−2e)).

Indeed the earliest active start is max(0,j−N) and the latest is
min(j,2e). Their lower and upper tolerances force the clipped value.
This leaves a low plateau of w positions, a strictly increasing middle,
and a high plateau of w positions. The statement holds separately on
each revolution even when the raw readings change.

Compare the last w clipped readings with the cyclic ramp. A middle
value identifies its phase immediately. A transition between different
values identifies a unique edge. A constant window of length w must
finish at the last position of its plateau. Thus the current phase is
known at the final sample, including across a wrap. The observer can
now predict which starts will succeed. There is no need to wait for
another N updates to check each candidate.

For sharpness use the ramp itself plus e as the display on the reversible
L-cycle. The successful phases are precisely 0 through 2e. Starting from
zero or one gives identical readings for 2e samples. No decoder can
distinguish these phases from those samples, even with the entire clock
law known. With e = 0 the empty observation provides no phase information.

For N = 1,000 and e = 2 the observer needs at most five readings to locate
one of 1,005 phases. This counts samples, not bits. A standalone exact
phase label distinguishing all phases needs at least ten binary cells.
No observation here recovers the hidden state within a phase.

[Lean](ClockReadout.lean) checks the forced ramp, unique phase of the
window's first sample, boundary crossing, sharp example and almost-sure
occurrence of indefinitely repeating runs under stationary saturation.
The final phase is the first phase plus w−1 modulo L. The argument uses
an order of updates and does not explain its origin. At N = w the two
plateaux have equal height and this argument fails.

Run atlas/check-clock-readout.sh and python3 -B atlas/test_clock_readout.py.
The test independently intersects display tolerances and checks end-phase
separation and the sharp example for 66 combinations of N and e.

[Reversible reader](SYNC_COUNTER.md) gives the exact internal state count for acquisition followed by K phase reports.
