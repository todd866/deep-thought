# Which motions can carry a message at minimum drag?

The [previous construction](SLIP_DRAG.md) encoded one bit per two phases.
At the critical ratio a = 3b with b positive, the full set of routes
admits more messages. A snapshot of the first n link comparisons at
half time has exactly F(n+2) possible patterns, where F(0)=0 and F(1)=1.

| Links observed | Earlier even-site code | Full midpoint alphabet |
|---:|---:|---:|
| 2 | 2 | 3 |
| 4 | 4 | 8 |
| 10 | 32 | 144 |
| 20 | 1,024 | 17,711 |

The 144 ten-link patterns can represent seven whole bits in one use.
Every route has the same initial and final phases. The midpoint observer
compares against the common starting record. An unchanged link reads one,
and an opposite link reads zero.

## What is optimised

For every finite prefix of n sites, require the total quadratic drag
on every finite partition of the unit time interval to be at most
4bn/3. Site i charges both the phase at i and the comparison of i with
i+1. The right-hand neighbour is part of the infinite chain. There is no
wraparound edge. Minimising only the limiting average could admit sparse
defects. This classification uses the stronger prefix requirement.

## Why the alphabet is exhaustive

1. The one-step endpoint cost is at least 4b/3 per site. Equality of every
   prefix budget forces each site to attain it.
2. Split time at any interior t. The increase in site cost over the
   endpoint value, multiplied by t(1−t), is b times the sum of three times
   the squared deviation of the phase lift from its straight line and the
   squared deviation of the comparison lift from its straight line. Both
   deviations must vanish. This excludes additional messages in the timing.
3. The endpoint cost bounds each absolute phase displacement by 2/3 turn.
   The alternating target leaves just the short signed third turn and
   the longer opposite two-thirds turn. The drag equality excludes
   consecutive long moves. Conversely every such sequence works.
4. At half time a long move has zero comparison displacement and a short
   move has half a turn modulo one. The entire route is therefore determined
   by the full midpoint record. Allowed prefixes start with zero followed
   by any shorter word, or one-zero followed by any word two sites shorter.
   The initial counts 1 and 2 give the Fibonacci recursion.

This is a constraint on messages under an assumed drag law. A finite
record does not determine the unobserved tail. Counting admissible motions
does not explain how a physical system selects or remembers one of them.

## Checks

Run atlas/check-slip-code.sh for eight Lean statements. In particular
classification quantifies over continuous lifted motions and records
identifies exactly the midpoint words counted by count. Run
python3 -B -m unittest atlas/test_slip_code.py for an independent
enumeration from the quadratic cost through 18 links. The ring counts
in SlipDrag use different boundary conditions.
