# How a record can organise a reversible system

Let x describe any number of channels, b one adjustable channel, and F(x)
the desired value of b. A one-bit register starts at r. Write the mismatch
b XOR F(x) into it by XOR, then use the register to toggle b.

[RecordFeedback.lean](RecordFeedback.lean) proves both operations are
permutations. The final channel is F(x) XOR r. The final register is
r XOR b XOR F(x). The target holds exactly when the initial register
was zero, and the original state can be restored.

Take 100 independent fair bits and choose F to be the parity of the first
99. With a clean register, the 100 outputs are uniform over even-parity
strings. Every 99-bit marginal is uniform because it has exactly one
even completion. The register carries the original parity. Thus the
system loses one bit of joint entropy and the register gains one.
With an independent register having error probability p the same counting
gives joint output entropy 99 + h₂(p) bits, where h₂ is binary entropy.
The total correlation is 1 − h₂(p) bits, exactly the initial register's
entropy deficit relative to a fair bit. These counting consequences are
on paper. The Lean proofs cover the reversible maps and the exact condition.

For equal-energy logical states at temperature T this transfers an amount
k_B T ln(2) [1 − h₂(p)] of nonequilibrium free energy from register to
system in the ideal endpoint accounting. This is no estimate of actual
heat. The coupling implements F, and the cost of accessing the channels,
building the coupling, preparing the register and repeating the cycle
remains unspecified. A passive measurement alone leaves b unchanged.
The model imposes the rule and does not explain why a particular rule
would arise or persist.

Run atlas/check-record-feedback.sh.

[Repeated feedback](FEEDBACK_LOOP.md) characterises when the current observation determines a consistent register and which distinctions must be retained.
