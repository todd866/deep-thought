# How many distinct collective messages can be hidden?

Suppose q messages each have a nonempty population of d-channel records,
with d ≥ 1. A complete record determines the message. Drop any single
channel and every remaining record must be possible under every message.
The assumption concerns possibilities alone. A partial observation may
still make one message much more likely.

The minimum is **q^(d−1) rows per message**. For six channels, two
messages require 32 rows each and three require 243 each. The earlier
[48-row example](ALPHABET.md) has three active values on one channel
but only two messages.

## What counting forces

Consider a partial observation and one new channel. Take a full record
extending that observation. Keep everything except the new channel
fixed. Each message must be attainable by choosing that channel's value,
and distinct messages require distinct choices. Thus each new channel
multiplies the number of possible observations by at least q.

With one channel left out, all these observations must occur for each
message. This gives the bound even if records may repeat and likelihoods
differ. At minimum size Lean proves two stronger conclusions.

* Any k channels exhibit exactly q^k distinct records across the populations.
* After any one omission, every possible partial record occurs exactly
  once in each population. This implies identical distributions when
  sampling rows uniformly. It imposes no requirement on external weights.

## Attainment

For messages modulo q, enumerate all strings of d−1 symbols. Put the
message plus the string sum modulo q in the first channel and the
string in the rest. Subtraction recovers the message. Changing one
omitted symbol compensates for changing the message. The Lean construction
works over any finite abelian group and represents the symbols by
distinct integer frequencies on a unit circle. It assumes exact histories.

[Lean proof](MessageCost.lean) · [Verification script](check-message-cost.sh)
