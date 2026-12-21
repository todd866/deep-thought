# The cost of asking the same question every time

Consider a driven rotor with 14 phases. Its initial phase is known.
It moves every other tick by 1 or 7 modulo 14 according to a hidden
input. The observer wants its exact phase history. Inputs are unrestricted.

**One fixed yes/no question about the current phase can fail forever.
Choosing between two questions using the previous decoded phase attains
the information limit.**

## Fixed phase sensors

A fixed sensor assigns one label to each phase, independently of time,
initial conditions and past readings. For immediate decoding given the
previous phase, the label must separate every pair of possible successors.

| Situation | Possible increments | Minimum number of labels |
|---|---|---|
| Known active tick | 1, 7 | 3 |
| Could also be a hold | 0, 1, 7 | 5 |

For an active tick the competing phases differ by 6. Repeatedly adding
6 gives a seven-cycle. Two labels cannot alternate all the way around.
SlipPalette.collision proves this obstruction. For any binary map choose
a starting phase where the two moves collide. Exchange the order of moves
1 and 7, keeping the same schedule. The two paths disagree for two ticks,
give identical binary readings at every tick, and rejoin exactly.
SlipPalette.erased proves the infinite-history ambiguity even when the
observer knows that starting phase and schedule.

When a hold is possible, group phases into pairs {x,x+7}. Each pair and
the next pair together need four distinct labels. With only four labels,
neighbouring pairs must have complementary sets of labels. Seven pairs
around the circle make this impossible. four_fail proves the obstruction
and upper supplies both optimal colourings. The five-label bound is for
immediate decoding across all starting phases. It allows no calibration delay.

## One bit per move plus one for the clock

At tick 1 record whether the phase changed. At each positive even tick
let x be the previous even phase recovered from the record. Exactly one
move has occurred since then. Reduce phases modulo seven. A move of 7
preserves the residue and a move of 1 advances it.

- If x has residue 6, ask whether the new residue is zero.
- Otherwise ask whether the new residue is odd.

The answer distinguishes the two candidates. The clock bit determines
which neighbouring even phase fills each odd tick. The observer can
reconstruct with at most one tick of delay. The question choice requires
no additional transmitted bit because both parties can compute it from
the same record. The initial phase and the decoder's working memory are
assumed available.

For 2n updates with n positive, this uses n+1 bits. Both possible clock
alignments and all 2^n move words give distinct paths even for a single
fixed initial phase. Any lossless record therefore needs at least 2^(n+1)
values. This counts records, with no thermodynamic assumption.

The [sampling result](SLIP_STROBE.md) concerns full phase readings.
Here even the one extra reading needed for calibration can be binary.
The upper bound applies to every downstream rotor of the chain. The
lower bound allows arbitrary inputs at that rotor, which a particular
upstream chain may be unable to realise.

Run atlas/check-slip-palette.sh and python3 -B -m unittest atlas/test_slip_palette.py.

## Consequence for hidden layouts

For the [99-trial experiment](SLIP_DOUBLE.md) the observer can now use
a single binary channel at tick 1 and every positive even tick, provided
the endpoint starts in a known phase. The prepared source can run without
waiting for feedback during each trial. Reconstruct the onset before
choosing the next trial. The earlier lower bound still permits the
stronger observer with access to all phases. This is a corollary of
combining the results. It does not assert that reconstructing the whole
history is the cheapest way to identify the layout alone.
