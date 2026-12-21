# A shorter internal clock for odd windows

For the [fixed-endpoint reader](ODD_WINDOW.md) with n = 2d+1 transitions,
write d = 2^a (2m+1). The paired design needs d+a+3 bits. For 101
transitions this narrows the known range from 51–58 to 51–54 bits.
The unrestricted minimum remains open.

[PairWindow.lean](PairWindow.lean) uses d+1 rotating bits, one half-step
bit e and a cyclic counter j of size q. The counter and word advance
together every second step. Read the front bit when e = g(j), and zero
otherwise. Toggle the front bit when open and the last bit when closed.
The initial half-step, counter and data are arbitrary.

At offset 2d the half-step is unchanged and the counter has advanced d.
The two gates must be opposite. Otherwise choose the half-step making
both closed, so toggling cannot flip endpoint parity. Conversely opposite
gates suffice. Only the first or last reading changes, since each interior
pair exposes its data once and the adjacent copy of the toggled endpoint
is closed. The window criterion gives the reversible reader.

The least counter size for this scheme is q = 2^(a+1). Every period of
a Boolean sequence negated by a shift d is even, since an odd number of
such shifts would invert the value even at a multiple of the period.
Restricting to even indices halves both an even gap and the period.
Iterating yields the divisibility constraint in necessaryPeriod. A gate
closed on the first half of the cycle and open on the second attains it.
At d = 50 this costs 51 data bits, one half-step bit and two counter bits.

Run atlas/check-pair-window.sh and python3 -B atlas/test_pair_window.py.
The tests exhaust all states for d = 1 through 5, sample d = 50, reject
shortened gates and enumerate gates through q = 8 for d = 1 through 12.
Memory capacity alone says nothing about heat or control work.
