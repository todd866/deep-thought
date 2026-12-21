# How much history can a changing sensor miss?

Fix a known initial phase in the 14-phase rotor and observe after each
active move (+1 or +7 modulo 14). A sensor can ask any binary question
about the current phase. It can change the question at every move,
with the entire schedule chosen in advance. It gets no second look at
a held phase. The decoder may use the complete infinite record.

**For every schedule and every start, one record is compatible with a
continuum of different histories.** The construction embeds an arbitrary
binary sequence, one independently chosen bit per eight moves. This is
a worst-case existence result. It makes no typicality claim.

## Why seven matters

Through six moves a single question suffices. Subtract the initial phase,
reduce modulo seven and take parity. The residue counts +1 moves, and
before move seven it has never wrapped. On the seventh move, each of
seven starting residues is possible. The possible successor pairs form
a seven-cycle. A binary labelling must give equal labels to two neighbours.

Steer to that pair's predecessor in six moves. Make either +1 then +7
or +7 then +1. The seventh reading is identical and the eighth phase
is identical. Repeat from the new common phase, using the question
scheduled for the seventh move of the next block. This construction
uses knowledge of the schedule to select the input histories.

In SlipOpenLoop, six and miss locate this boundary. step and physical
realise the paths with legal inputs in the original driven rotor at
even observation ticks. flat proves equality of every observation,
hidden recovers each free bit from the underlying path, joins proves
reconvergence, and continuum proves injectivity. This infinite family
uses arbitrary drives. A finite closed deterministic machine with a
fixed initial state would have just one trajectory.

## Can a collective sensor get around it?

Let d be any positive finite number of independently driven rotors.
Allow an arbitrary joint map from all current phases to d bits per move.
It may mix coordinates freely. After six moves, vary the first rotor
over its seven reachable phases while every other rotor moves by 7 six
times and returns to its initial phase.

For each candidate starting configuration the seventh move has 2^d
successors. If all can be distinguished, every output occurs exactly
once. Divide these successors by the first rotor's move. One half is
shared with the neighbouring configuration around the seven-cycle.
Consequently any particular output must alternate between the two
halves around an odd cycle, which is impossible.

Theorems odd_columns and joint prove the collision for arbitrary finite
arrays. different and rejoin prove that the successor states differ
and complementary moves restore a common phase vector. The block
argument can therefore be repeated. The explicit infinite embedding
is formalised for one rotor.

## What memory buys

The [adaptive reader](SLIP_PALETTE.md) chooses its question using the
previous decoded phase and recovers every move with one bit. Running
it independently on each coordinate fits the same d-bit budget. The
distinction is access to earlier readings when choosing the question.
An observer allowed to compare successive states directly has that
extra access. This theorem does not restrict a general encoder with
memory, or establish that physical observers face this particular model.

Run atlas/check-slip-open-loop.sh and python3 -B -m unittest atlas/test_slip_open_loop.py.
