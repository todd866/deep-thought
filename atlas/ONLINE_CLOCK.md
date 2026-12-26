# What feedback buys a finite observer

The [dyadic clock](DYADIC_REPLAY.md) alternates perfectly in parity while
its first register flips after steps 1, 2, 4, 8, … . Compare two tasks on
the same 513 triples, indexed 0 through 512.

* A four-state autonomous machine must miss at least 168 triples by the
  [replay inequality](TOLERANT_REPLAY.md), since 512 ≤ 3E + 8.
* Give the observer the initial triple and let it see the true triple
  after each forecast. A fixed rule with no persistent memory misses
  only nine of the next 512 triples.

Feedback supplies fresh information at every step. These are distinct
tasks, and the comparison does not price that information.

## One prediction rule

The current triple is (x, x XOR y, y_next). Its parity c alternates.
Predict the next triple as

    (x, x XOR y_next, y_next XOR (1−c)).

Only the assumption that x stays put can fail. Failure occurs exactly
when the current index is a positive power of two. Through prediction
index 2^k inclusive there are k+1 mistakes, irrespective of how many
internal driver states have been visited.

## Why even unlimited training cannot remove the last mistakes

Fix a deterministic predictor with M internal states. Its update and
guess can depend arbitrarily on its state and the current true triple.
No external time index is provided. Let a = 2^k. Throughout the a
prediction indices a+1 through 2a, the first register is constant,
and it flips immediately after the final index.

There are at most 4M combinations of internal state and current triple
in this interval. If a combination repeats, correct guesses at both
positions force the same next first bit. The other two bits then follow
from the current triple. Induction propagates the match until one
position hits the flip and the other remains inside the constant run.
Hence perfect prediction on this interval requires a ≤ 4M.

For every b with 2^b > 4M there must be at least n mistakes through
prediction index 2^(b+n). The simple rule makes b+n+1. Thus any fixed
finite predictor can improve on the rule by at most a constant number
of mistakes at these endpoints. The error fraction can tend to zero
while the number of mistakes grows without bound.

## Attainment on one chosen interval

For a divisible by four, the triple reveals the index modulo four as
2y+c. Advance a counter modulo a/4 after phase three, starting at zero.
Predict a flip only at phase zero with counter zero. This marks multiples
of a, exactly one of which lies in (a,2a]. The construction targets this
particular interval. No fixed finite counter covers all later intervals.

[Lean](OnlineClock.lean) proves the forecast law, error count and lower
bounds. The matching counter construction is given above. The
[tests](test_online_clock.py) enumerate all 256 memoryless first-bit rules
on selected intervals and check the counter through a = 16384.
Run atlas/check-online-clock.sh and python3 -B atlas/test_online_clock.py.
