# A reversible reader from the geometry of a window

The [fixed-zero endpoint problem](PARITY_BOUNDARY.md) asks for a finite
reader whose error parity depends only on its starting state. There are
n updates. All earlier inputs and all hardware states are allowed.

## From a necessary condition to a construction

[WindowReader.existence](WindowReader.lean) proves an equivalence for n ≥ 2.
On the very same finite state space, such a reader exists exactly when
there are permutations P,T and a binary observable f with the following
property. Write down f(s), f(Ps), …, f(Pⁿ⁻¹s). Replacing s by Ts leaves
the interior readings fixed and flips the XOR of the two endpoints.

To construct the reader, use P for input zero and T after P for input
one. Write δ(s) = f(Ts) XOR f(s). From updated state s and next bit b,
guess f(s) XOR (b AND δ(Ps)). The intermediate sums of readings change
by just δ under T until the last reading. At that step the change is
exactly one. The earlier fixed-endpoint criterion then gives the desired
reader. This tests existence for some starting label. A prescribed
physical label needs an additional identification.

## Odd lengths

For n = 2d+1 ≥ 3 use a cyclic phase of size n and d+1 binary cells.
P advances the phase and leaves the cells alone. At even phases 2j,
read cell j. At odd phases read zero. T toggles the cell indexed by
floor(phase/2). For an even starting phase this changes the first
reading. For an odd starting phase it changes the last. Every cell is
read exactly once per revolution, so the XOR of the full window is
the data parity. This last identification follows on paper and is
tested for n = 3, 5, 7. [OddWindow.upper](OddWindow.lean) verifies
existence, the symmetry and the state count for every d ≥ 1.

Together with [WindowBits.capacity](WindowBits.lean), the minimum whole
bit count is between d+1 and d+1+ceil(log₂ n). The earlier n-bit reader
also works, improving the upper bound at small n. At n = 101 the interval
is 51 to 58 bits before the [paired construction](PAIR_WINDOW.md)
narrows it to 51 to 54. No exact odd optimum is claimed. The phase is part of
the hardware budget, and the initial phase is arbitrary.

## A law independent of the implementation

[WindowLaw](WindowLaw.lean) covers every positive length and every
fixed-zero reader with starting label L. The two label classes have
equal size. The permutation that takes a zero update and then undoes
a one update exchanges them. Initialise N hardware states with probability
2g(L(s))/N per state, where g is any binary probability law. For fair
independent inputs preceding the final zero, the exact joint law is

    Pr(errors = e, final state = y) = 2g(parity(e)) / (N · 2ⁿ).

The earlier error bijection gives exactly one input pair for each output
pair, and its starting label is the observed parity. The final hardware
is uniform and independent of the errors. Dropping any one error makes
all remaining errors and the final hardware jointly uniform, even if g
was concentrated on one label. The full error string recovers the label.

If the label is realised as a two-level bath bit with fixed gap Δ and
initial excitation probability u, its mean energy rises by (1/2−u)Δ.
This paper consequence assumes the energy assignment and the initial
within-class uniformity. Hardware satisfying the same parity rule can
retain a biased inactive component if this preparation condition fails.
Neither a free endpoint nor spontaneous physical formation is derived.

Run atlas/check-window-reader.sh, atlas/check-odd-window.sh and
atlas/check-window-law.sh. Tests in test_odd_window.py enumerate inputs
and starting states through seven transitions for the odd construction.
test_window_law.py checks all 960 valid four-state two-transition readers
at three biases and includes an inactive-bit counterexample.
