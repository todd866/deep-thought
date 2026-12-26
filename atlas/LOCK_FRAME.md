# A lock record can carry its own boundaries and direction

The [fixed-count code](LOCK_CAPACITY.md) assumed a known start. A reader
can instead enter a clean binary stream at any tick, facing either way.
Given the code parameters, it can recover direction, frame boundaries
and every complete message inside the clip. The limiting payload rate
remains **0.3704571988… bits per tick** as the permitted delay grows.

## A marker made of the same oscillations

A digit d is a zero followed by 2+d ones. Let n be the number of digits
per payload chunk. Their sum is 2n and every digit is at most three.
Consequently there are at most floor(n/3) zero digits in any chunk.
Put r = floor(n/3)+1 and build each frame in digit order as follows.

    2   [r copies of 0]   [2r copies of 3]   (payload chunk, 2) repeated h times

The initial marker has mean digit two, as do every chunk and separator.
Thus every frame has the same triple frequencies as the compulsory
five-phase clock, counting triples by their starting positions across
arbitrary joins. Every run of agreement lasts two to five ticks.

Between successive binary zeros count ones and subtract two. Reversing
a clip reverses this list of complete digits. The only r consecutive zero
digits are inside the marker, since separators isolate every payload.
They are preceded by digit two and followed by digit three. The reverse
signature has these neighbours exchanged and is impossible forwards.
Both signatures include the closing binary zero so a partial run cannot
masquerade as a shorter one.

The [reader](lock_frame.py) searches the binary clip for those signatures,
orients it, then decodes complete frames. Offsets in its result refer to
the forward-oriented clip. A clip starting partway through a marker may
miss that frame, which was already incomplete. With frame length L, any
2L−1 consecutive bits contain a whole frame. This assumes a continuing
stream of the same format, known n and h, and no damaged bits. Detection
of a signature is not a general validity check for arbitrary inputs.

## Price of the timing information

With Cₙ payload choices per chunk, L = 5(1+3r+h(n+1)). Taking h=n gives

    5n² ≤ L ≤ 5(n²+2n+4).

Even rounding down to whole bits separately in each chunk gives
n floor(log₂ Cₙ) bits. Dividing by L gives the same limit as the
unframed code. For n=h=100 this is 18,000 payload bits in 51,015 ticks.
The directional signature fixes a convention shared by sender and reader.
It establishes playback orientation within that convention.

There is also a cost in dynamics. Marker positions recur exactly every L
ticks. With a uniformly random starting phase, the observable stream has
a periodic phase even when successive messages are independent. The
construction establishes asymptotic capacity with growing acquisition
delay. It does not establish the same result at fixed delay or under a
mixing requirement.

[Lean](LockFrame.lean) checks the zero budget, marker balance, composition,
signature asymmetry and overhead. [Audit](check-lock-frame.sh).
[Tests](test_lock_frame.py) round-trip all 44,803 ten-digit payloads in
both directions, exhaust all cuts of three consecutive three-digit
payloads at the guaranteed clip length, and check large-frame counts.
The arbitrary-stream parsing and limiting rate deductions are on paper.

[Bounded counting error](LOCK_DISCREPANCY.md) explains the forced clock and supplies a variable-length mixing encoder with the same limiting rate.
