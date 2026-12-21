# Initial precision versus sampling time

Grant the observer the entire visible binary sequence of the
[smooth reversible shift](SILENT_SHIFT.md). Give them one additional
measurement of the initial first coordinate, with absolute error
strictly below r. To recover hidden bit n, counting from zero, the
largest possible open error radius is

    r(n) = (7/80) × 16^(−n).

This holds for every fixed visible sequence, with an unrestricted
decoder and worst-case hidden continuation. Each extra step costs
four more binary digits of absolute precision.

| Hidden bit | Initial radius | Radius at the intervening step |
| --- | ---: | ---: |
| First | 0.0875 | 0.25 |
| Second | 0.00546875 | 0.25 |
| Third | 0.000341796875 | 0.25 |

The last column is a sufficient tolerance from the earlier noise theorem.
It requires access to the first coordinate at update 2n+1. The two
columns describe different observation protocols. Neither covers new
disturbances to the evolving state.

## Why the constant is sharp

One visible-hidden pair consumes two base-four digits. Holding the
visible history fixed, the current hidden bit contributes 3/16 and all
later hidden bits together can cancel at most 1/80. This leaves a gap
of 7/40. At each earlier matching pair the gap contracts by 16.
A one followed by zeros versus a zero followed by ones attains the
minimum distance. Their midpoint defeats every decoder above half the
gap. Below that open radius the two possible observation sets are
disjoint. The proof uses an existence decoder without a runtime bound.

This is a property of this particular encoding. The sequence is stored
in the initial condition. Waiting makes a fine distinction observable
at a coarse scale, without generating fresh information.

[Nine Lean theorems](SilentPrecision.lean) · Run `atlas/check-silent-precision.sh`.
See `spread`, `separate`, `attain`, `sharp` and `trade`.
