# One orbit closure contains a continuum of different histories

The [bounded clock test](CLOCK_BUDGET.md) asks whether one permitted shift
fits a finite list of scalar readings. We can prescribe **any infinite
sequence of outcomes** at scales 0, 16, 32, … by choosing the initial phases
of one oscillator bank. The frequencies, amplitudes and tests stay fixed.

## How to encode a word

For bit k equal to one, place a marker at mode m = 16k+3. Its contribution
to the time shift is 4ᵐ. At mode j use the sum of shifts from markers at
or below j. This is always a finite sum. A new marker rotates its own
mode by half a turn and all faster modes by whole turns.

At scale N = 16k, earlier markers total less than the allowed shift 4ᴺ.
If the bit is zero, this shift aligns the modes through N+13, enough to
pass. If it is one, mode N+3 is near −1. A pass would force it within
1/4 of +1. Thus one means failure and zero means agreement. Intermediate
scales are not independently specified.

In [ClockWords.lean](ClockWords.lean), `read` proves this rule. The theorem
`recurrent` places ones at the square indices. The widening gaps give a
**single** configuration with arbitrarily late, arbitrarily long runs of
passes at consecutive scales, followed by failures. This answers the open
question in the bounded clock note. Scale indexes the test's precision
and shift budget. It does not count elapsed oscillator cycles.

## Which differences can a change of clock erase?

`orbitCriterion` proves that two encoded banks lie on the same real time
orbit exactly when their words differ in only finitely many positions.
Finite differences sum to a single time shift. Conversely, every fixed
shift has vanishing effect on slow modes, whereas a different marker
leaves a phase separation of at least one in chord distance.

Repeat every bit at arbitrarily late positions. Then even one original
difference survives every possible shift. The theorem `distinctOrbits`
gives a different orbit for each infinite binary word. Yet `compatible`
and the [uniform trace theorem](CLOCK_ORBIT.md) put all these banks in
the closure of the same reference orbit. Arbitrarily accurate uniform
approximation permits unbounded changes of clock origin.

The information is supplied by the initial conditions. The proofs do
not show that a physical system generates these words, or that the
continuous search over shifts can be decided from noisy data.

Run `sh atlas/check-clock-words.sh` and `sh atlas/check-tests.sh -p test_clock_words.py`.
The controls check all 64 six-bit words, a finite change of origin and
the boundary of each marker-free test window.
