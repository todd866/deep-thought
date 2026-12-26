# When can a finite reader outgrow a fault?

The [protected clock](PULSE_WALL.md) has a particular pattern that
cannot first appear. There is also a more general obstruction, requiring
a different hypothesis. It allows the time to settle to depend on the
whole initial condition.

Take a stationary source, a reversible reader with K possible memory
states, one fixed initial reader state b and a set of permitted source
preparations C. A fault can be any fixed test of the joint state, including
one defined by the next few outputs. The source drives the reader and
evolves independently. Fix an offset k. Suppose the set A of preparations
in C with a fault at k has stationary probability p > 0, measured **before**
conditioning on C.

For every 0 < q < p/K there is a preparation in A for which every
length-n window **starting at k** contains at least nq faults. Hence no
finite warm-up can eliminate all faults for every allowed preparation,
even if its length is chosen separately for each run.

## Proof

Each return to A with memory b repeats the original fault k updates
later. Apply the [blank-return inequality](BLANK_DENSITY.md) with
mark set A. The starts in A that ever fall below q in return frequency
have mass at most Kq. Since that is strictly less than p, some start
has the claimed lower bound for every prefix. The reader can use its
memory to delay a replay. The bound accounts for that memory.

## Applying this to the exchange network

On any countable locally finite graph of ordinary two-ended edges,
there exists a stationary law giving every allowed finite prescription
positive probability. Exhaust the graph by finite edge sets. Sample the
legal microscopic pairs there uniformly and extend by equal, nonblank
bits elsewhere. Each finite exchange permutes its legal pairs. For a
fixed finite prescription on S, fix also every incident neighbouring
edge outside S to equal nonblank bits. The enlarged set has finite
size m. Conditional on any admissible exterior at least one completion
out of at most 6^m works. The prescribed event therefore has probability
at least 6^(−m), uniformly once the exhaustion contains this set.

Take a diagonal subsequence on the countably many finite cylinder
probabilities. The limits are consistent and define a law, for example
by recursively splitting a unit interval according to successive prefix
probabilities. Every finite observation and its one-step inverse image
depend on finitely many edges. The finite-volume permutation therefore
gives stationarity for these observations in the limit. The lower
bounds persist. No spatial independence or thermal interpretation is
required.

If C, the reader update and the fault test depend on finitely many
edges, any possible fault at a specified k has a finite witness, so
p is positive. A uniform guarantee of eventual fault-free operation
then requires fault-free operation from the beginning. For example,
take a fault to mean that a local display differs from its value six
updates later. A finite preparation that guarantees eventual period
dividing six for **every** exterior already guarantees it from the start.

This leaves open unbounded writable memory, restrictions on the remote
initial conditions, a changing observation region and approximate success.
The [Lean proof](LocalReplay.lean) checks the replay inequality, the
frequency conclusion and the warm-up obstruction under the stated
stationary and measurable hypotheses. The finite-graph exhaustion and
the application to local tests are paper arguments. Run
`sh atlas/check-local-replay.sh`.
