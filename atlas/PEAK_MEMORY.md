# The memory cost of counting only new highs

[Return Rhythm](RETURN_RHYTHM.md) gave a regular phase per signed count. That count can decrease. Suppose we register a pulse only when it exceeds all previous values. How much memory does the detector need?

Start at zero. Each input is +1 or −1 and the walk may fall at most one below its previous maximum. Equivalently there are no adjacent minus signs. The detector starts at the peak. A minus takes it to a dip. A plus always takes it to the peak and emits a pulse precisely if it was already there. The signed position equals the number of pulses minus the current deficit (zero or one). Thus the pulse count is the running maximum. Counting those pulses externally is a separate task.

## What reversibility forces the detector to remember

One ordinary working bit suffices indefinitely. Now require each input to induce a permutation on internal states, with a fixed readout and no separate history used to invert the update. The input sequence itself is supplied. After every legal prefix of length at most N the detector must know whether a further plus would emit. Including that last query matters.

The exact minimum is **F(N+2)** states with F(0)=0 and F(1)=1. For 10 steps it is 144, for 20 it is 17,711 and for 100 it is 927,372,692,193,078,999,176 states (70 bits). This is exponential growth in states and linear growth in bits.

Let P and D be the sets of states reachable at the peak and dip at one depth. They are disjoint because the next plus must give different answers. The plus permutation takes their union to the next peak set. The minus permutation takes P to the next dip set. Starting with sizes (1,0), the sizes therefore evolve as (p,d) ↦ (p+d,p).

There is also a decoder. At positive depth, the response to a hypothetical plus tells which input arrived last. Apply its inverse and repeat. Given depth and final state, the entire input is recoverable, including the locations of the retreats. This argument depends on the one-step limit. It does not apply to arbitrary walks.

## Matching construction on paper

Use all legal length-N words as states. Their count obeys the same recurrence by grouping words by final symbol. Start with all pluses. Answer yes for an empty word or one ending in plus. Minus never emits. At N=0 both updates are identity. Otherwise use these two permutations.

* For plus, rotate a leading plus to the end. Reverse the word if it starts with minus. These branches map bijectively to the legal words ending in plus and minus respectively.
* For minus, apply that same permutation and then toggle the final sign if the penultimate sign is absent or positive. The toggle is an involution.

Before N inputs, the oldest slot is still a padding plus. Hence the first operation simply shifts and appends plus. A legal minus is taken only at a peak, so the toggle occurs and appends minus instead. At every prefix the word is exactly the input padded on the left. No external step counter selects the update.

## Where the information can go

Allow a fresh false output bit at each step. On plus use (peak,blank) ↦ (¬blank,peak). On minus use (peak,blank) ↦ (¬peak,blank). Both are permutations. On legal inputs the second component now carries the pulse and working memory stays at one bit. This consumes prepared output space. No heat bound follows without specifying a reset process and distribution.

In a system satisfying the return criterion, successive new highs visit consecutive phase indices even after backtracking. An alternating −,+ walk can stall forever. The detector presupposes signed inputs, an initial peak and an ordering. It explains the cost of retaining forward progress under those assumptions. It does not select an orientation or guarantee a next event.

## Verification scope

[Lean](PeakMemory.lean) checks the lower bound, impossibility for finite closed memory at unlimited horizon, history decoder, one-bit detector, local position identities and reversible output gates. The explicit word construction above is a paper proof. [Peak Capacity](PeakCapacity.lean) proves the matching upper bound and exact minimum for all horizons by a binary encoding. [Peak Starts](PEAK_STARTS.md) gives the sharp fraction of ready states. [Tests](test_peak_memory.py) check both permutations and every legal word through N=16, enumerate smaller permutation pairs through N=3, and check the output gates. Gemini reviewed the horizon convention and suggested the independent small-machine enumeration. Run `atlas/check-peak-memory.sh` and `python3 -B atlas/test_peak_memory.py`.
