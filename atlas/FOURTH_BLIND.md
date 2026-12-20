# The geometry of unavoidable blind spots

Fix any input in the [binary selector model](TRIPLE_SENSOR.md). Suppose
a detector never sounds at reset and always detects one, two or three
switches. Give its input record exactly 2n possible values on n sites,
so 2^b = 2n for b bits. This is equality in the capacity bound.
The encoder and alarm may be nonlinear.

**Every triple of distinct sites has exactly one fourth site that restores
the original input record.** The four-switch response is indistinguishable
from reset on the changed input, so the alarm must stay silent. The fourth
site may depend on the initial input. These are simultaneous changes,
or equivalently changes observed only at the endpoints. Intermediate
readings could expose them.

## The argument

Assign each vertex of the binary cube its record value. Look at the n
values on its immediate neighbours. At adjacent vertices these two sets
are disjoint, since any shared value would hide a change at one or three
sites. Each set has size n since any repetition would hide a pair.
Together they exhaust all 2n possible values.

The neighbour sets therefore alternate between a set and its complement
at every step. After three flips the original value must occur on exactly
one neighbour. Returning by any of the three sites would hide a pair,
so that neighbour supplies a distinct fourth site.

The same argument forces a global property. Given a reference input,
membership of the final record in its neighbour set reveals the parity
of the entire walk, even with repeated switches. This makes every odd
change visible by comparison, though an arbitrary alarm need only flag
the changes in its specification.

## Counting and controls

The invisible four-element sets at each input form a Steiner quadruple
system. Each triple belongs to one block and each block contains four
triples. Thus there are C(n,3)/4 invisible sets among C(n,4), a fraction
1/(n−3) for n ≥ 4. At eight sites that is 14 of 70. This counts record
collisions. A poorly chosen alarm can miss additional changes.

[Lean](FourthBlind.lean) checks the neighbour partition, walk parity,
unique completion and forced silence. The counting argument above is
on paper. [Tests](test_slip_fourth_blind.py) check the explicit XOR
construction at all four- and eight-site inputs. At five sites even a
minimum four-bit record allows 16 values where the bound requires 10.
The tested encoder uses all 16, yet the triple 0,1,4 has no completion.
Using all bit patterns alone is insufficient.

Run `sh atlas/check-fourth-blind.sh` and
`sh atlas/check-tests.sh -p 'test_slip_fourth_blind.py'`.
