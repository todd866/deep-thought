# How often must an anonymous clock look?

The [lifted clock](LIFT_CLOCK.md) used real, unwrapped increments.
[SampleClock.lean](SampleClock.lean) replaces them with a sequence of
unordered phase snapshots. Assume n ≥ 2, noiseless observations, all
rotors present and the initial winding residue known.

The sharp worst-case limit is **less than 1/(2n) turns of net displacement
per rotor per interval**. Net displacement here is signed and unwrapped,
with the bound applied to its absolute value. At equality, even the
entire unordered picture can be ambiguous.

## Reading the clock

Let S be the sum of the unwrapped phases, in turns. A snapshot gives
S modulo one by adding the observed phases on the circle. This operation
ignores their ordering. The desired output is S/n modulo one.

Take the difference of consecutive circular sums in the interval
[−½, ½). If the true change in S has magnitude below ½, this difference
is exact. Update the integer winding count modulo n when the sum crosses
a branch cut. The stream theorem proves correct output at every sample.
The observer needs the preceding circular sum and the n-state counter.
The initial snapshot alone cannot generally initialise the counter.

Bounding each rotor by 1/(2n) strictly suffices by the triangle inequality.
The sum criterion is stronger. Two rotors can make a million turns in
opposite directions and still contribute zero net change to S.

## Why the endpoint fails

Start from a regular n-gon and rotate it rigidly either way by half a
gap. The resulting sets coincide after cycling the labels, while every
clock that tracks common rotations must give readings 1/n turn apart.
Identical pasts can precede these two alternatives. More stored history
cannot resolve this particular ambiguity. The bound concerns guarantees
across all configurations. Known labels or a known direction change
the observation problem.

Run atlas/check-sample-clock.sh for the Lean audit and
python3 -B atlas/check_sample_clock.py for an independent exhaustive
grid check. The grid uses 4n ticks per turn and a shifted branch cut.
