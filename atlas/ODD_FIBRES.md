# A whole binary sequence behind one continuous movie

Fix any registered state of the [completed wave](ODD_SUSPENSION.md).
Choose a finite depth k. Record every phase through k at every real
time, backwards and forwards. There is a family indexed by all infinite
binary sequences that gives exactly this movie. No continuous path in
the enlarged space joins two different members.

[OddFibres.lean](OddFibres.lean) proves four properties.

* **sameMovie** fixes all observed phases for every real time. At integer
  updates these are also the original finite wave records.
* **finiteInput** and **finiteRead** give both directions of continuity
  for prefix agreement. Each output level uses finitely many input bits.
  Each selected bit can be distinguished at some finite deeper level,
  uniformly over all sequences in the family.
* **separate** says that two encoded states can be joined by a path
  exactly when their bit sequences are identical.
* **diagonal** takes any countable list of starting states and produces
  a record with the same observed movie outside all their path components.

## Construction

Start with weight P equal to the observed prefix period. Move to a
deeper prefix whose period is a multiple of P and exceeds 4P. Repeat.
At each stage, either add the current weight to the update index or
leave it unchanged, according to a bit. Every later choice is invisible
modulo every earlier weight. Enumerating pairs of natural numbers and
reading the first coordinate repeats each bit arbitrarily late.

The partial sum stays below half the next weight. A continuous path
would give a fixed integer offset between the two records, by the
[path classification](ODD_PATHS.md). At sufficiently large weights that
offset is too small to allow a wrap between the partial sums. Their
ordinary difference must then be constant. Subtracting consecutive
differences forces the chosen bits to agree from then on. Repetition
forces every original bit to agree.

This gives a copy of the space of infinite binary sequences inside
each such observation fibre, with one representative per distinct
path component in the constructed family. The completion matters.
The ordinary integer orbit alone has only countably many states.
The bits are choices of initial state, with no claim about physical
storage, randomness, or the cost of writing the states.

Run atlas/check-odd-fibres.sh against the pinned wave at df1ba57b8.

[Preparation sensitivity and prior art](WAVE_AUDIT.md)
