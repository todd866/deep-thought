# How much of the speed difference depends on the clocks?

The [arrival law](SLIP_TRANSIT.md) gives D+F forward updates and D−F
inverse updates for distance D and F clock disagreements, measured on
common update slices. A site-dependent choice of time origin removes
the entire correction on a line. Both deadlines then have label D.

[SlipReslice.histories](SlipReslice.lean) gives a bijection of solutions
of the untrimmed phase recurrence over integer time, with any source
history at site zero. Write F(j) for the number of disagreements before
rotor j, with F(0) = F(1) = 0. If x is the staggered history then the
following history y satisfies the synchronised equation.

    forward     y(j,t) = x(j,t + F(j))
    inverse     y(j,t) = x(j,t − F(j))

The inverse transformation subtracts the same signed offset. All sites'
local time intervals, order and phase values are preserved. The offsets
have opposite signs because the inverse experiment counts steps in the
opposite direction. No rates are fitted.

## Why the full nonlinear equation survives

At the receiving site's moving update t the synchronised left neighbour
holds its phase from t to t+1. On an agreeing edge the shift does not
change the sample. On a disagreeing edge it exchanges those two samples,
which give identical kicks. The shift also corrects the moving parity.
The argument works in both directions of the correspondence.

This changes which distant events are called simultaneous. It does
not speed up a machine monitored by a common external clock, or
identify simultaneous initial preparations across the two conventions.
In the 302-site example the raw deadlines remain 401 and 201. The
shifted endpoint labels are both 301. A difference between these raw
deadlines alone cannot establish an intrinsic arrow of time.

## An obstruction at a junction

Require a single integer offset per vertex that aligns update parity
and preserves the sampled neutrality for every locally admissible
sender trace. In coordinates where the receiving update is zero,
the sender holds from zero to one. Any sample outside that pair can
be distinguished by a trace that is neutral on the pair and nonneutral
elsewhere. Thus an agreeing edge forces zero offset difference, and
a disagreeing edge forces +1 forward or −1 inverse.

The theorem diamond considers two routes sharing both endpoints.
The first has zero mismatches. The second has two. They agree on
endpoint parity, yet require incompatible endpoint clock offsets.
Their two-update relative delay survives any common change of endpoint
origins. The theorem concerns the stated local preservation criterion.
It does not prove that every restricted dynamical ensemble realises
the distinguishing trace, or specify how signals combine at a junction.

The Lean proof concerns the integer-time recurrence with fixed timing
layout. The simulation independently compares interior slices of the
finite timer permutation with a synchronised run over multiple counter
cycles. The correction gates and the moving marker are outside this proof.

Run atlas/check-slip-reslice.sh and python3 -B -m unittest atlas/test_slip_reslice.py.
