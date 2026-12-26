# Moving a message through the order of events

The [fixed streams](FIXED_QUEUE.md) used to require someone to supply the
interleaving. A single reversible update now generates it. The program
depends only on message length. The initial source supplies all the bits.

## One pass

For k bits prepare a blank register of width at least k+3, a rotating
source holding the bits in arrival order, and a rotating instruction list.
The list contains two fixed writes, k identical groups of three instructions
and one fixed reply. Its length is 3(k+1). Lean lists the message newest bit
first, so the source starts with its reverse.

Each tick executes one instruction. A writes one, Z writes zero and R replies
with echo one and tag zero. Each group consults the front source bit to
choose AZR for zero or RAZ for one. After its third instruction the second
register position contains that bit. XOR it into the source head, then move
the resulting zero to the back. After the final R the source is entirely
zero, the program has returned to its initial position, and the register
contains the full message in the even-parity encoding.

To reverse a tick, undo the program rotation. If the instruction ended a
group, undo the source rotation and XOR with the **current** second register
bit. This recovers the selector before the register command is inverted.
That order proves reversibility even off the prepared trajectory.

## Where the information came from

Any deterministic generator of all these command traces requires at least
2^k distinguishable starts because their reply positions identify the input.
The construction attains this count of prepared starts. The entire machine
has more states. The rotating program supplies a phase and the model assumes
discrete updates. It derives neither a physical clock nor a heat cost.

## Can it run again?

A blank destination recurs immediately after a pass exactly for the
all-ones input. For positive k the cleared source then drives an all-zero
pass, leaving a nonblank destination. Thus at most two consecutive passes
meet the blank-register preparation condition. This refers to the register
and instruction machine. A physical implementation with pending requests
would also need to handle the old queue. The inverse always recovers the
original input. Clearing the source transfers information to prepared space.

[Lean proofs](OrderTransfer.lean) cover the inverse, generated trace,
transfer, rewind, source bound and blank criterion. Run
`atlas/check-order-transfer.sh` and
`python3 -B -m unittest discover -s atlas -p test_order_transfer.py`.
The tests enumerate all 1,023 messages through nine bits and check the
permutation on every program phase, source and register through three bits.
