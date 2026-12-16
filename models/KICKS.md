# What survives a disturbance to the system itself?

Take the [reversible two-cell array](ARRAY.md). A single second cell may flip. Later cells respond to the changed state. Give the observer every cell of the final state, with perfect readings. Can the observer guarantee a correct answer about the start?

On the integer line, with all starts allowed, **every nonconstant guaranteed answer into a Hausdorff space is discontinuous everywhere**. Even so, a rule that examines the entire infinite tail can recover a whole binary stream. Changing the allowed preparations gives a third outcome. A finite reader can recover each requested symbol if the copies are placed suitably for the delay.

## Three copies per symbol

Write each symbol in three first cells. Leave the second cells arbitrary. Each tick replaces the pair at j by the second bit at j and the XOR of the old pair at j−1. Allow at most one second-cell flip anywhere, at any tick from 0 through t inclusive. For t = 3, the first four symbols occupy twelve sites in both layouts.

| Arrangement of first cells | After three ticks |
|---|---|
| `AAA BBB CCC DDD` | Two messages can have identical complete endpoints. |
| `ABCD ABCD ABCD` | Each message is recoverable by local inversion and majority vote. |

**Exact collision.** Start one run with every bit zero and flip the second cell at site 2 after tick 3. In another run, set the first cells at 0, 1, 2 and the second cell at 1. Leave every other cell zero. Flip the second cell at 3 after tick 1. Both runs end with only the second cell at 2 on. The first messages differ at A. Waiting longer cannot separate the runs. [KickAdjacent](KickAdjacent.lean) proves equality on the whole line. [KickThreshold.sharp](KickThreshold.lean) proves adjacent triplication works exactly for t ≤ 2.

**Repair.** For a chosen delay t, repeat each block of t+1 symbols three times. Undo the dynamics on the observed window. A flip made after p steps can change the reconstruction only in the interval from i−p to i, where i is the affected site. At most one of the three copies of a given symbol lies there. Take a majority vote on the reconstructed triple. [KickSpread](KickSpread.lean) proves the bound. [KickCode](KickCode.lean) constructs the placements and proves the decoder correct and continuous. For a block of t+1 symbols, the [window implementation](kick_code.py) reads both cells at 3(t+1)+t consecutive endpoint sites, discarding one right boundary per inverse step. Each symbol has finite cost. The complete infinite stream still requires infinitely many output bits.

The code uses a known delay, agreed alignment and an imposed preparation rule. No optimality of the spacing is claimed. The comparison holds replication and payload size fixed. The exact collision permits different initial second rows, just as the code definition does.

## Why the unrestricted line behaves differently

Now allow **all** preparations. Restrict the possible flip times to the beginning or the end of a run of positive length. The observer is told neither the site nor the time. A clean run is possible.

Join two endpoints by an edge when the same preparation can produce either. Each edge uses admissible one-fault or clean histories. A path compares separate experiments. It never licenses repeated damage in one run.

* [KickFront](KickFront.lean) tracks the rightmost changed site. An early flip at j−t+1 toggles the final first bit at j, leaving all first bits farther right unchanged.
* [KickWindow](KickWindow.lean) matches any finite pattern by moving along edges. Set the desired first bits from right to left, then use late flips to match the second bits. Every connected component of this graph realises every possible pattern on every finite observation window.
* [KickDense](KickDense.lean) uses the product topology of discrete cell pairs. Every attained value of a guaranteed label has a dense set of preparations. If the label is continuous at even one preparation, uniqueness of limits forces every value to equal its value there. The argument needs no regularity assumption on the decoder. It also applies when additional fault times are allowed.

The graph can have many distinct dense components. [KickTail](KickTail.lean) assigns a separate infinite subsequence of nonnegative sites to each output bit using a pairing function. The bit is one exactly when that subsequence of the initial first row is eventually all ones. Undo the known run on the endpoint. Any one allowed fault leaves at most a finite discrepancy. All these tail tests therefore survive. Every binary stream occurs, even after prescribing any finite initial window. No finite inspection can decide eventual agreement on all inputs.

[KickWhole](KickWhole.lean) allows a fault at any one of the t+1 time boundaries, just as for the repetition code. The same discontinuity theorem and infinite tail example hold. The interleaved decoder is continuous on the entire space. Its correctness guarantee is restricted to the code. Any extension of the encoded message to all starts that was robust everywhere would have to be nowhere continuous.

## Closing the line into a ring

Keep the two possible fault times and allow every start. Let the wiring be one cycle of length n, a power of two. The number of independently assignable bits recoverable with certainty from the endpoint is

* zero when 3 does not divide the gap t,
* gcd(n,k) when t = 3k.

For t = 3k let s = gcd(n,k). Sum the final first bits modulo two on each orbit of the wiring raised to s. These are the original parities. Every guaranteed decision is a function of them and all combinations occur. [KickGap](KickGap.lean), [KickRead](KickRead.lean) and [KickCount](KickCount.lean) give classification, direct readout and size. For n = 4 the gaps 1, 3, 6 and 12 protect respectively 0, 1, 2 and 4 bits.

For general wiring, write Hₜ(v) for the first row reached from (0,v) in t steps. [KickChannel.classify](KickChannel.lean) proves that two starts must receive the same answer when their first rows differ by an element of the image of Hₜ. Conversely, every label constant on these classes admits a decoder. The proof uses unrestricted preparations to connect single-cell changes, and [reversibility](KickImage.lean) to transfer the resulting equivalence back to the start.

For a known period P, [KickPeriod](KickPeriod.lean) reduces the image to the gap gcd(t,P). When P = 3n the reduced gap is a power of two or three times one. [KickScale](KickScale.lean) identifies the corresponding images as the whole row space or the differences along a power of the wiring. [KickParity](KickParity.lean) and [KickTransport](KickTransport.lean) prove that these differences are precisely the rows of zero parity on each orbit.

The size assumption matters. At n = 3 and gap 5 the response to a second-row impulse covers the entire first row. The image consists of the two uniform rows. Two relative parities survive. The [finite replay](kick_replay.py) checks the actual partitions by enumerating common endpoint records. It also permits an exactly-one-fault control, which excludes the clean run and can change the answer.

## Prior work and scope

Interleaving is an established way to protect against clustered errors. [JPL’s telemetry handbook, §2.6.2.3](https://deepspace.jpl.nasa.gov/dsndocs/810-005/208/208C.pdf#page=35) describes the principle for Reed–Solomon words. Here the cluster appears when we reverse the array dynamics after a single physical change. The exact three-tick threshold uses this update law and the unrestricted second cells.

For finite experiments, the component construction is the support-graph description of the Gács–Körner common part. See [Salamatian, Cohen and Médard, §II](https://arxiv.org/pdf/1604.03877#page=2) and [InfoTheoryLib’s formal common-part theorem](https://www.nerini.org/infotheorylib/docs/InfoTheoryLib/Network/CommonInformation.html). Putting positive mass on each allowed finite history recovers the same components. Our classifications count classes without specifying their probabilities. The line proof instead quantifies over every allowed history and uses the product topology. It makes no claim about almost-sure recovery.

## Replay

```sh
python3 -B models/kick_replay.py 4 6
python3 -B models/kick_replay.py 3 5
python3 -B models/kick_code.py
python3 -B -m unittest models.test_kick_replay models.test_kick_code
```

[Tests](test_kick_code.py) compare the explicit collision and a matched simulation. At three ticks the latter covers 16 messages, each with a clean run and 66 possible time/site faults in the simulated region. In 1,072 trials per layout, inverse-and-vote fails 128 times for adjacent copies and zero times for interleaving. These counts use a fixed background and a specified decoder. The separate collision proof rules out every decoder over the full allowed family.

This experiment addresses stability of a supplied code. The dynamics alone do not explain how a population selects the spacing, shares a clock or maintains the allowed family of preparations.
