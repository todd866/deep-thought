# The same game can hide every monotone pattern of reader access

For a fair computational input bit $b$, define $d(S)$ as twice the best guessing probability of reader group $S$ minus one. A group may pool everything its members hold. Necessarily $d(∅)=0$, $0≤d≤1$, and adding readers cannot decrease $d$ because they may ignore extra data.

**These are the only restrictions** for finitely many readers with unrestricted correlated classical preparation and enough private storage. Every such profile can accompany the same player transcript, even if the players choose which target bits to flip and repeat the interaction adaptively. The distinction is between a reader's ability to learn a bit at an intermediate time and actually exporting a copy that survives reversal.

## One target bit per reader

Give every reader a target bit initially equal to the same fair random bit $R$. Prepare additional classical shares of $R$ in private storage. None of these variables initially depends on the players. The write flips each target controlled by Alice's first bit. Each reader now has $R⊕b$. Only the targets interact with the players.

First implement a zero-or-one profile. For every minimal winning group distribute an independent additive sharing of $R$ among its members. Choose a uniform string of their length whose XOR is $R$, using fresh randomness conditional on $R$ for each group. A winning group recovers $R$ and hence $b$. A losing group sees a proper subset of each string. Every such projection is uniform independently of $R$, and the joint projection is a product conditional on $R$. Even with the masked bit the group learns nothing. This uses the classical monotone formula construction of [Benaloh and Leichter](https://www.cs.umd.edu/~gasarch/TOPICS/secretsharing/monotone.pdf).

For intermediate values draw a common threshold uniformly in $(0,1]$ and enable exactly the groups with $d(S)$ at least that threshold. Give each reader the interval index between consecutive distinct values, including endpoints 0 and 1 in the partition. This takes finite storage. Only the interval probabilities may require arbitrary real weights. A nonempty group knows whether it wins and wins with probability $d(S)$. On the remaining runs it can only guess. Thus its best success is exactly $(1+d(S))/2$. Reserve space for all groups and pad unused slots if fixed hardware is desired. The construction can use exponentially many shares.

## Why the players cannot distinguish the profiles

The players can manipulate their own ancillas and use controlled X gates on any target subset. Targets otherwise remain idle and the players cannot read the private shares. In the joint X basis all these gates are block diagonal. Each initial computational string gives the same uniform X diagonal, even when the target bits are identical. Therefore the argument for [one mixed target](SQUARE_MIXED.md) applies to every block. For each transcript the reduced player output is the uniform average over fixed X signs. Neither the sharing rule nor the threshold weights enter that average.

For the [original magic-square plan](SQUARE.md), flipping all targets once gives 7/9 for any positive reader count. Flipping them all twice restores 9/9 if readers leave them untouched. The same scores allow a perfect copy readable by every individual, a bit recoverable only by unanimous cooperation, or no information anywhere in the readers' holdings.

## What happens if somebody keeps the answer?

Let a winning group coherently compute $b$ into a clean external bit and keep it. On the two computational branches that bit is now orthogonal. Undoing only the target flips leaves those branches distinguishable and the fixed score stays at 7/9. More generally let group $S$ export the decoded bit when enabled and leave a blank otherwise, with no other disturbance. Averaging over the threshold after undoing the flips gives

$$p_{echo}(S)=1-2d(S)/9.$$

Thus a controlled export by a cooperating group turns hidden access into a measurable score change. The identity depends on this exact export protocol. Unrelated dephasing can mimic it. The exported bit could itself be uncomputed if accessible. No irreversible dynamics or independent preparation of the readers is assumed.

[Exact enumeration](test_square_readers.py) checks every monotone three-reader profile on the grid 0, 1/2, 1, all coalitions, and the residual coherence with and without export.

[Partial copies](SQUARE_EXPORT.md) give different optimal recovery scores for readers with the same initial guessing accuracy, depending on how often each has a reliable answer.
