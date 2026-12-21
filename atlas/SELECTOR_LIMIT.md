# The optimal reversible age marker for long horizons

Keep the [evidence register and clock model](SELECTOR_CLOCK.md) fixed.
Let H = floor(N/2). If H ≥ 2e² + 3e, the minimum additional marker size
for worst-case error e through update N is **H − e + 1**.

For N = 200 and e = 5, ten labels suffice after the history is complete.
During the process, 96 states are necessary and sufficient. Exact timing
requires 101. Both online sizes fit into seven binary digits. The
difference in state counts alone gives no heat or work saving.

## Construction

[SelectorSkip](SelectorSkip.lean) reads the evidence tick count L.
Each update advances L by one or two. Age minus ceil(L/2) increases
by one precisely when ceil(L/2) stays fixed. Each such event advances
floor(L/2). Ignore events until the new floor(L/2) exceeds 2e, then
count them by a cyclic translation. At most 2e events are lost, so
adding e to the count plus ceil(L/2) gives the required accuracy.

The count is at most both max(0, floor(L/2) − 2e) and N − ceil(L/2).
It therefore fits in max(0, H − e) + 1 states without wrapping.
This upper bound works even outside the stated regime.

## Why no smaller marker works

[SelectorLimit](SelectorLimit.lean) uses blocks of one or two updates
whose evidence agrees at every block boundary. Let w(n) be the number
of reachable markers after n blocks. Both block maps are permutations,
so w cannot decrease. Every marker has a witness of length at most
n + w(n) − 1. To see this, trace a short predecessor whenever possible.
Each forced long step requires a width increase. The opposite argument
gives a witness of length at least 2n + 1 − w(n).

Past H blocks the long witness might overshoot N. Suppose the marker has
at most H − e states. At H + d blocks for d ≤ e, a history with at least
2e(d+1) updates to spare still has a long witness within the horizon.
Induct from d = 0. Choose the long predecessor if possible and append
its block to a short witness of that predecessor. The width bound puts
this extension within N. Agreement at the endpoint bounds the length
difference by 2e, leaving enough slack for induction. Replacing the
predecessor by its long witness costs at most another 2e by agreement
there. The resulting extension still fits.

At H + e blocks the all-short history has the required slack by hypothesis.
Its long witness differs by at most 2e, forcing w(H + e) ≥ H − e + 1.
The sufficient horizon condition need not be sharp.

## Coupling to a larger system

The marker measures the memory needed to keep a distinction usable.
The [parity exchange](ARROW_SUPPLY.md) addresses a different question,
how efficiently a prepared distinction can become a collective constraint.
A reversible exchange can use a clean bit to impose one parity relation
while transferring the old parity into the register. Repeated operation
must account for that outgoing information. The clock theorem supplies
no source of clean bits and assumes no thermal bath.

Run atlas/check-selector-skip.sh, atlas/check-selector-limit.sh and
python3 -B -m unittest atlas.test_selector_limit. Small block searches
allow independent permutations at each depth and test only block histories.

## Reuse test for a one-bit record

The [general register bound](REUSE_ENTROPY.md) is now verified in Lean. Start with m independent
uniform n-bit blocks and an independent register of entropy h bits.
Apply any permutation to the whole ensemble, retaining a single outgoing
bit S. Call the output blocks Y₁,…,Yₘ. Then

    sum_i [n − H(Yᵢ)] ≤ mn − H(Y₁,…,Yₘ) ≤ 1 − h.

The first inequality is subadditivity. The second follows from entropy
conservation and H(S) ≤ 1. Within-block total correlations sum to at most
the same bound since each output bit has entropy at most one. No
independence assumption on the output blocks is needed.

A succession of parity exchanges puts the prepared bias into the first
block. The second receives the first block's old fair parity. Alternatively
a reversible controller can move the same relation from block to block.
The inequality counts simultaneous retained correlations, so repeated use
of one relation remains possible. Testing that distinction requires a
task and a measure of the benefit obtained on each use. These are entropy
bounds with no assumed Hamiltonian or elapsed physical time.
