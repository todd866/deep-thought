# Adaptive reads under hidden messages

This extension of [MESSAGE_COST.md](MESSAGE_COST.md) considers
q messages, d channels (d ≥ 1) and N rows per message. A complete record
determines the message, while omitting any single channel leaves every
remaining record possible under every message.

Consider deterministic policies that read d−1 distinct channels
sequentially, choosing each next channel from prior values. Because each
occurring transcript omits one channel, single-channel replacement makes
it possible under every message. At each step, varying only the queried
channel distinguishes all q messages, so every occurring prefix branches
at least q ways and at least M = q^(d−1) transcripts occur.

With uniform messages and uniform rows, every occurring transcript
appears for all q messages and forces at least q−1 errors. Total
correct guesses are at most qN−(q−1)M of qN. At N = M, only chance
accuracy (1/q) is possible. For d = 6, q = 3 and N = 270 (M = 243), at
most 324 of 810 succeed, a 40% bound.

## Attaining the bound

For d ≥ 2 start with the additive construction and append N−M copies
of one existing row per message. Choose that row so every free symbol
equals the message. Read the free channels in order and guess the last
symbol. On the original rows this succeeds once across q messages for
each free string. On the extra copies it always succeeds. The set of
possible records stays unchanged, so every omission still leaves all
messages possible.

The largest achievable accuracy is therefore 1 − (q−1)M/(qN).
The gain above chance comes from multiplicities. Extra rows need not
produce a gain if their frequencies remain balanced. The result assumes
a fixed record during observation and no access to row identifiers.

[Lean proof](AdaptiveCost.lean) · [Verification script](check-adaptive-cost.sh)
