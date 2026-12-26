# Who times the nine corrections?

The [sparse decoder](SPARSE_CORRECTIONS.md) replays 513 triples from
nine pulses over 512 transitions. Close the timing loop by requiring a
deterministic sender with a specified initial state and no external clock
input. Count its available states separately from the eight receiver
states. Use the same two receiver gates throughout.

| Sender architecture | Minimum sender states at 512 transitions |
|---|---:|
| Independent sender, arbitrary deterministic update | 258 |
| Independent sender, reversible update | 511 |
| Sender reads receiver, arbitrary deterministic joint update | 44 |
| Sender reads receiver, reversible joint update | 86 |

The pulse schedule is identical. A gate flips the first register exactly
when a pulse is present, so the target determines the schedule uniquely.
The feedback construction gives the sender free access to the receiver
state. It counts memory, leaving the cost of wiring, update logic and
synchronisation outside the model.

## Independent sender

For P a power of two at least 4, consider transitions 0 through 2P−1.
The last pulse is at P. If two sender states at positions i < j ≤ P+1
coincide, put d = j−i. For d < P the pulse at P must recur at P+d,
inside the silent tail. For d = P the initial pair is either 0,P or
1,P+1, which give conflicting outputs. For d = P+1 the pulse at 1
would recur at P+2. Thus P+2 states are necessary. A chain through P
followed by one silent sink attains the bound.

For a reversible update, any repeat implies a return to the start at
the difference d. The same argument rules out d ≤ P+1. For larger d
through 2P−2 the pulse at 1 would recur in the silent tail. A cycle of
length 2P−1 suffices because the first and last signals are both silent.

## Sharing state across the coupling

Write the visible triple as (x,h), where h = t mod 4. The register y and
clock bit c recover h = 2y+c, and the triple gives x, y and c. The allowed
gates advance h by one modulo four and either retain or toggle x.

Take P = 4^k with k ≥ 1. The visible prefix at times 0 through 2P
has no positive period shorter than its length. A period below 2P−1
would give the same period for its successive XORs, contradicting the
pulse argument. The shift 2P−1 changes phase. The shift 2P changes x
because there are 2k+1 pulses before it. In a reversible joint system
every visited state is therefore distinct. Each occurrence of a given
visible state needs a different hidden state.

The runs with x = 1 have lengths 1,4,16,…,P. Each run except the first
visits all four phases equally. The singleton is at t = 2. Hence
(x,h) = (1,2) occurs M = 1 + (P−1)/3 times. This is a lower bound on
hidden capacity.

For attainment, extend the orbit by three readings. Toggle x at 2P
then keep it zero through the return at 2P+4. Every phase now occurs
P/2+1 times. The least frequent phase among x = 1 occurs (P−1)/3 times,
so no state with x = 0 exceeds M either. Number the visits to each
visible state from zero. Link the resulting distinct joint states in
order into a cycle. For each phase the same number of unused slots
remains. Match them bijectively to the unused slots of the next phase.
All transitions use an allowed gate. This gives a permutation of the
entire joint state space, including the unvisited states.

Thus (P+2)/3 hidden states suffice and are necessary. The asymptotic
sixfold ratio of independent to feedback sender states corresponds to
roughly 2.58 bits of log capacity. For P = 256 the binary registers
require nine and seven bits respectively. Both use the same receiver.

[Lean](SenderMemory.lean) verifies signal uniqueness, both independent
lower bounds, and the general multiplicity bound for reversible feedback.
The dyadic multiplicity count and matching constructions are given above.

## Finite check without reversibility

At 512 transitions, exact suffix comparison finds that the first possible
joint repeat is position 261, returning to position 257. Indeed, a
repeat at j with earlier index i forces the entire suffix starting at j
to equal the same length segment at i. The first 261 outputs therefore
require distinct joint states. Their largest visible-state multiplicity
is 44. Number those occurrences as before, send the last to the state
at 257, and allow every unused slot to advance phase without changing x.
This attains 44 with a deterministic joint update. The 44-state result
uses the finite search and this construction.

[Tests](test_sender_memory.py) check the independent constructions through
P = 16384, the joint permutations for powers of four through P = 16384,
and both suffix searches for 512 transitions. Run atlas/check-sender-memory.sh
and python3 -B atlas/test_sender_memory.py.
