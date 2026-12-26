# When a complete history still hides direction

The [two sensors](DIAL_DIRECTION.md) see a dial with 2n ticks. The first lights on [0,n), the second on [m,n+m), with 0 < 2m ≤ n. Hold the speed fixed at d ticks per sample in either direction, with m < d < n. These speeds all admit a misleading pair of readings. What if the reader keeps everything?

Write g = gcd(n,d). A forward start x has a backward explanation for its **entire record** exactly when

    x mod g ≥ m.

Consequently the fraction of uniformly chosen starts that remain ambiguous forever is max(0,g−m)/g. Increasing speed can restore direction. At n = 6 and m = 2, a step of three hides one third of starts. Forward from 2 and backward from 5 both repeat 11, 11, 00, 00. A step of five leaves no ambiguous starts. The same sensors and the same memory give different answers.

## Why it works

Fold each half-turn down to [0,n). The sensors disagree in the first m ticks of that interval. Knowing the first sensor and whether they disagree is equivalent to knowing both sensors. This is the encoding used in Lean.

Suppose opposite motions agree and the forward dial visits that short interval. The backward dial must also be there, so its next step crosses a half-turn boundary. To match it the forward dial must cross too. Its new folded position has fallen by n−d and is still in the short interval. Repeating this would drive a nonnegative integer below zero. Thus every matching history avoids the short interval entirely.

The folded positions visit exactly the residue class of x modulo g by Bézout’s identity. Its smallest representative is x mod g. If it avoids the short interval, reflect the remaining portion of each half-turn in its midpoint. The reflected start n+m−1−x moves backwards and produces the same two readings forever.

Lean uses integer sample indices. Forward-only observation suffices because both traces repeat after 2n samples, or more tightly after 2n/gcd(2n,d). The excluded half-turn step d = n equals its own reverse.

The observer already has ordered samples. This limits what a memory can recover about a reversible motion given that order. It does not explain the origin of the order.

[Lean proof](DialHistory.lean) · [Axiom audit](check-dial-history.sh) · [Independent enumeration](test_dial_history.py) using the original sensors for every allowed offset, speed and start through 50 ticks.
