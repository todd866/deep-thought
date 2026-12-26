# A three-state reader can discard the history

Take the [two half-turn sensors](DIAL_DIRECTION.md) on a dial of 2n ticks, offset by m with 0 < 2m ≤ n. Every update moves d ticks in a fixed direction, m < d < n. The starting phase is unknown. The [history theorem](DIAL_HISTORY.md) says precisely when an entire record has an opposite-direction explanation.

A reader can recognise every resolvable case without storing that record or counting ticks. **Report only when the sensors go from disagreement to agreement.** If the first sensor stayed the same, report forward. If it changed, report backward. On the twelve-tick dial with offset two and step three, 10 → 11 reports forward, 01 → 11 reports backward, and 00 → 11 says nothing. All three end on the same reading.

## Why the event suffices

During disagreement the folded position r is below m. A forward step that crosses the half-turn boundary lands at r+d−n < r, still in disagreement. So a forward exit keeps the first bit. A backward step from r crosses the boundary because d > m. Every exit therefore distinguishes the directions.

Let g = gcd(n,d). If the whole history distinguishes direction, the orbit visits r = x mod g < m. Since g divides n−d, this r is below n−d. The next forward step leaves disagreement. Reducing the visit index modulo n puts the exit within n updates. Conversely an exit rules out every opposite explanation.

For backward travel the disagreement indicator traverses the same cyclic word in reverse. Its period divides n. A forward exit implies an entry somewhere on that cycle, hence an exit backwards too. Reversing the two entire candidate histories preserves equality. This last symmetry argument is on paper.

## What costs memory

Retain one of three states after each update. Either the sensors agreed, or they disagreed with first bit zero, or they disagreed with first bit one. Three states suffice and are necessary for this exact event report from the first pair. For any allowed speed, the steps 0 → d, n+m−1 → n+m−1−d and −1 → d−1 all end on 11 and require three distinct answers. The lower bound concerns this reporting rule. A reader allowed to delay or change the report has a different task.

An event certifies direction immediately. Interpreting **silence** as permanent ambiguity requires knowing that n updates have passed. The reader has no such counter. It consumes ordered updates and overwrites its state. The reversible dial supplies the motion, while the cost of implementing the reader reversibly remains open.

[Lean](DialEvent.lean) checks the two signs, the forward history equivalence with a finite bound, the reporting rule and its memory lower bound. [Axiom audit](check-dial-event.sh) · [Independent test](test_dial_event.py) compares both directions with complete records through 50 ticks.
