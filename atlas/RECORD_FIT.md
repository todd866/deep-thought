# When a visible finish forces a hidden clock

Imagine eight possible starting symbols. The display goes blank for
100 steps. On step 101 the device must give the same answer for every
input. How much memory does it take?

**If the answer is blank, 715 states suffice. If the answer changes
the display, the minimum is 815.** Both answers are constant. The
difference is whether the device has to mark the end of the wait.

The count assumes a finite machine with a fixed reversible update, one
preparation per input, and a fixed display. The initial reading is the
input itself. Blank is one of the eight symbols. The step number is
never supplied to the machine. No later behaviour is prescribed.

[What if the device can choose when to finish?](FINISH_TIME.md)
Removing the deadline can force one answer to arrive late at the
minimum state count.

## How a clock becomes necessary

Suppose every input must leave blank at the same finish. Could a
hidden state at age 20 on one run also occur at age 30 on another?
Advance both by 71 steps. One display must still be blank and the
other must show an answer. A fixed deterministic update from identical
states cannot do that. This argument works for every pair of unequal
ages from preparation through the last blank. At equal ages, reversibility
also keeps all the preparations distinct.

Thus the hidden state determines **both the input and the age** across
all these runs. The result applies even when there is spare memory.
There need be no separate counter or publicly readable clock. What
matters is that a decoder exists on the full state.

If blank is a permitted answer, the answer table must actually use it
for the following saving to apply. Pick an input whose answer is blank.
It can go straight to the preparation for blank. An observer of the
entire state then cannot tell age one of the first run from age zero
of the second. Every minimum machine takes such a shortcut.

## Exact price of retaining age

Let n be the alphabet size, H the number of blank steps, z the blank
symbol and b the answer table. Let d count the symbols missing from
the image of b. In the table below n = 8, H = 100 and z = 0.
A common clock means the same decoder must return the correct age
on every run from 0 through H inclusive.

| Answer table at step 101 | d | Minimum states | With common clock |
| --- | ---: | ---: | ---: |
| Any permutation | 0 | 708 | 808 |
| Always 0 | 7 | 715 | 815 |
| Always 1 | 7 | 815 | 815 |
| 0 becomes 1, all other inputs unchanged | 1 | 809 | 809 |

For every b the exact cost **with a common clock** is

$$
N_{\rm clock}=n(H+1)+d.
$$

Without requiring a clock, the minimum is

$$
N_{\min}=N_{\rm clock}-
\begin{cases}
H & z\in\operatorname{im} b,\\
0 & z\notin\operatorname{im} b.
\end{cases}
$$

At positive H, a minimum machine admits a common clock **if and only
if no answer is blank**. The extra H states in the first two rows
buy a precisely specified distinction. Their price is independent of n.

This quantifies the [one-spare-state example](ERASE_AGE.md). Relative
to the basic reset minimum n + H(n−1), each spare state can remove
one distinct answer from the first extra column, up to n−1. This is
attainable by merging inputs into blank. Losing blank itself incurs
the additional H. For eight inputs, one spare state can reduce eight
distinct answers to seven. Seven spare states let the display stay
blank on every run for another step.

## Why matching gives the exact minimum

Consider a wider problem. Each preparation x has a prescribed record
wₓ of the same length L. Even identical records may represent different
prepared states. The order *inside* each record is given. No placement
of those records on common cycles is specified.

For each ordered pair x,y find the smallest positive delay t at which
the remaining suffix of x agrees with the prefix of y. In symbols,

$$
w_x(t+j)=w_y(j)\quad\text{whenever }0\le j<L-t.
$$

Delay L always works. Self-links are allowed. Match every preparation
to a successor, using each destination once, to minimise the sum of
delays. **This minimum equals the fewest internal states.**

* In a finite permutation, follow each preparation until the first
  visit to any preparation at positive time. These visits permute the
  preparations. The intervening segments, including their starts and
  excluding their ends, are disjoint. Each length must respect the two
  records, so their sum bounds the matching cost from above.
* Conversely, for a matched edge of delay t, lay down the first t
  readings of its source on t states and connect the last to the next
  preparation. Every state has one successor and one predecessor.
  After crossing an edge, the remaining required readings are a
  shorter prefix of the next record. Induction checks even records
  that cross several edges.
* At equality the segments exhaust all states. Each has the shortest
  compatible delay for its destination, and the matching is optimal.
  Multiple optimal matchings can give different dynamics.

For the blank interval, the record is x, then H blanks, then b(x).
Arriving at another preparation during the blanks is possible only if
both that preparation and b(x) are blank. Then delay one works. Otherwise
a matching answer permits delay H+1. A mismatch takes H+2.

Choose one source for every attained answer and pair the remaining
sources with the missing symbols. These choices attain the lowest
possible cost at every destination simultaneously. Requiring age to
be decodable forbids every return to a preparation through step H.
The same matching still works with all short edges extended to H+1.
The position on a segment now gives the clock.

## What was verified

[RecordFit.lean](RecordFit.lean) proves the general lower bound,
construction and equality conditions. [ResetTable.lean](ResetTable.lean)
proves the two prices, joint recovery and the common clock criterion.
The [finite solver](record_fit.py) computes a minimum matching, checks
a dual certificate, and builds the actual permutation. The
[tests](test_record_fit.py) also search small physical permutations
directly, allowing arbitrary hidden labels and repeated readings.

The model derives a requirement for elapsed-step memory from observable
behaviour. It assumes ordered updates, preparations and exact readouts.
It does not derive an arrow of time, a physical time unit or a heat cost.

```sh
sh atlas/check-record-fit.sh
sh atlas/check-reset-table.sh
python3 -B -m atlas.record_fit
sh atlas/check-tests.sh -p 'test_record_fit.py'
```
