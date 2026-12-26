# A finite witness to unbounded replay memory

Take the [autonomous reversible machine](AUTONOMOUS_TRACE.md) with
integer driver t starting at zero and advancing by one. The first label
is a pulse at positive powers of two. The second alternates 0,1.
Starting from x = y = 0, emit (x, x XOR y, y XOR (t mod 2)), then toggle
x on a pulse and y on odd steps. The triple parity is always the clock bit.
Comparing the first bits of successive triples recovers each pulse.

For a power of two P ≥ 16, observe steps 0 through P+1 inclusive.
What is the smallest autonomous deterministic machine that replays
this finite record exactly? Future behaviour is unrestricted.

| P | Clock only | Full triples | Full triples, reversible |
|---:|---:|---:|---:|
| 16 | 2 | 15 | 18 |
| 64 | 2 | 57 | 66 |
| 512 | 2 | 449 | 514 |
| P | 2 | 7P/8 + 1 | P + 2 |

## Lower bounds

A repeated simulator state at i < j forces all observed outputs from j
onward to match those starting at i for the same duration. Put d = j−i.
An injective update lets us cancel i steps. Returning to the start at d
forces d even by clock parity. If d < P the pulse at 1 would recur at
the odd index 1+d > 1. If d = P the pulse there contradicts silence at
zero. So reversible replay needs all P+2 states.

For a general update put q = P/8. Suppose j ≤ 7q. The same start argument
excludes i = 0. The pulse at P must match one at P−d. That index is
strictly above q and below P, leaving 2q and 4q. At 4q the first register
differs from its value at P because exactly one pulse intervenes, counting
4q itself. At 2q we have d = 6q and i ≤ q, forcing a pulse at 7q to
match the one at q. This is impossible. Thus states 0 through 7q are
distinct. These bounds grow without limit on one fixed trajectory.

## Attainment

Reversible replay cycles through the entire prefix. For general replay,
store steps 0 through 7q and loop back to q+1. The suffix beginning at
7q+1 matches that beginning at q+1 through the observed endpoint.
Their first registers agree because the intervening pulses are 2q and
4q. Their second registers agree because 6q is divisible by four and y
has period four. Both intervals then encounter their next pulse at the
same offset, at P and 2q respectively. This proves attainment for even q.

[Lean](DyadicReplay.lean) checks the clock, pulse decoder, both lower
bounds and impossibility of finite replay forever. Attainment is the
paper argument above. [Tests](test_dyadic_replay.py) cross-check the
minimum search against explicit loops through length 29, search dyadic
endpoints through P = 512 and test the construction through P = 131072.
Run atlas/check-dyadic-replay.sh and python3 -B atlas/test_dyadic_replay.py.

These are state counts. For P = 512 both full replay machines fit in
ten binary state bits or fewer (nine for the unrestricted machine).
The driver already supplies unbounded integer storage and discrete order.
The stream has a short generating rule. No claim of algorithmic randomness,
physical energy expenditure or spontaneous emergence of time follows.
