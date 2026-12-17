# Local winding selection and the price of a persistent answer

The [crossing selector](SQUARE_CUP.md) needs a whole loop's parity. On a periodic L × L grid it can run at every site after exactly D = floor(L/2) ticks of latency. A separate question is how much internal state a reversible recorder needs once the winding data arrive.

## Input and locality

At ticks 0,1,… supply independent pairs of flat binary edge fields. Each field is uniform over all flat assignments, equivalently two independent fair periods plus a uniform vertex gradient. This law can be obtained by adding the gradient of independent vertex bits to the earlier phase carries. It is a supplied correlated distribution. Readers see only outgoing positive-direction edge bits at their own site and may send messages one grid step per tick. The target sign is the first crossing sign whose two horizontal periods X are not both zero. Its two vertical periods Y are independent of that selection. All records concern classical bits.

For each field send the horizontal bit both ways around its row and the vertical bit both ways around its column. Accumulate XORs, counting an even ring's opposite site once. After D steps each horizontal and vertical ring has been covered. Square closure makes these answers independent of the row and column chosen. Every site obtains the same sign without a distinguished coordinator. Pipelining separate packets for each arrival permits one result per tick after the initial delay. This version allows bandwidth growing with L. Reversible transport can keep the inputs, route copies by cyclic shifts and accumulate into blanks by XOR. Workspace for routing and any later reversal is separate from the recorder below.

### Exact accuracy at a deadline

No site can improve the estimate by using partially arrived fields. For a pair younger than D, toggle all horizontal bits leaving a column at horizontal distance D from that site. This changes the horizontal period, preserves flatness and does not affect the site's past light cone. The same argument uses a distant row for the vertical period. Independent toggles in both fields show that all four periods remain uniform conditional on everything from that pair in the cone. This uses uniform flat fields. Access to the unmasked rotor profile or a summary shared in advance would require a different argument.

At tick t there are m = max(0,t−D+1) completely readable pairs. With probability 1−4^(−m) at least one qualifies. Otherwise the eventual sign is fair given the available data. The optimal prediction accuracy is therefore **1−4^(−m)/2**. Exact certification without guessing becomes possible at the first qualifying arrival plus D, with mean tick D+1/3. On the eight-site ring, tick 3 gives 50%, tick 4 gives 87.5% and tick 7 gives 511/512.

## A finite reversible recorder

After transport, each pair supplies a symbol c in {wait,+,−} with probabilities 1/4,3/8,3/8. The recorder starts blank. Its visible output must remain blank until the first sign, then display that sign at every later step. Require correctness on every word of length n. For each input symbol the update is a permutation of the internal states. The input is read once and left unchanged. Past symbols cannot be reread, and no history can be sent elsewhere. Even a time-dependent permutation and display map require **exactly 2n+1 states** at minimum.

For either sign b, suppose k states displaying b are reachable. Feed b to all of them and to one still-blank state. Injectivity gives k+1 distinct states now displaying b. Both signs thus need at least n states each, plus the blank. To attain this, store the sign and an age 1 through n. Advance every signed age below n by one. For input b send blank to age one of b, wrap age n of b to blank, and wrap age n of the other sign to its own age one. On wait fix blank and wrap both signs separately. The wraps are unreachable before the deadline. The rule is reversible for every input, including on states never used.

No fixed finite recorder in this model works forever. A countable permutation version uses integer ages on both sign tracks. Advance ages by one, inserting blank between ages zero and one of the incoming sign, and fix blank on wait. Only positive ages are reached after writing. Thus the public value can stop changing while internal motion continues. A growing tape, access to prior inputs or a write-once environment would change the accounting.

### Worst-case capacity and typical information

The signed-age construction also minimizes Shannon entropy at step n for this input law. For each sign separately its reachable masses in decreasing order are 3/8, (3/8)/4, …, (3/8)/4^(n−1). Blank has mass 4^(−n).

For any competing recorder, the mass of any k states displaying one sign is at most the first k terms of this list (or the total if k ≥ n). Induct on the step t. For k < t, condition on the fresh input. By injectivity the k states draw from at most k previous states. If one or more predecessors are blank, at most k−1 old signed states contribute, plus at most the entire blank probability 4^(1−t). That is smaller than the kth listed mass because k ≤ t−1. Otherwise use the previous k-state bound. The fresh input is independent, so averaging preserves the bound. For k ≥ t use the total. Concentrating the entire blank mass in one state is also optimal.

These partial sums imply minimal entropy within each output class by concavity. Equivalently they maximize the sum of positive parts above every threshold, so they minimize every piecewise-linear concave sum and hence entropy by approximation. As n grows, the minimum entropy approaches 1 + H₂(3/4)/(3/4), about 2.082 bits, with H₂ the binary entropy in bits. The worst-case state count still diverges. This is an information bound, with no thermodynamic cost model or extra physical time coordinate assumed.

[Implementation](square_latch.py) and [tests](test_square_latch.py) exhaust binary rings through length nine, every three-symbol word through length eight, finite update permutations and exact reachable masses. The arbitrary-size claims are written proofs.

[Continuous reversible recorders](SQUARE_AREA.md) trade finite state count for preparation precision and admit a sharp finite-volume bound.
