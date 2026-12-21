# Three readings recover twelve phase levels under unknown gain and offset

For each observation, let every sensor in a bank report g times its
ideal signal plus b. The gain g is positive. Both parameters may vary
arbitrarily between banks and observations. The decoder gets neither.

## Why three readings suffice

Take the readings A, B and C at reference angles π/6, π/2 and 5π/6.
Two contrasts recover the phase vector up to positive scale.

    (A − C) / √3 = g sin t
    (A − B) + (C − B) = g cos t

Project this vector against the eleven reference directions. Each
reconstructed signed area equals g times the ideal one, so every sign
survives. The [phase decoder](PULSE_RANK.md) reads all twelve levels
per bank with absolute timing error strictly below π/24. Six raw readings
across two banks therefore suffice for all 128 programs.

## Why two cannot suffice

Any ordered pair of real readings can be shifted and positively scaled
to (0, −1), (0, 0) or (0, 1). A decoder that works under every such
transformation can distinguish at most three labels, even with arbitrary
fixed encoding functions and perfect timing. This lower bound concerns
one bank, one observation and no external calibration.

## What to preserve before making a record

A gain of one and offset of two make all eleven raw signs positive in
each bank, for every program. Taking differences before thresholding
preserves the distinctions. The [independent error result](RANK_NOISE.md)
assumed bounded additive errors. Here the distortion can be arbitrarily
large but must be shared. The proof uses exact arithmetic and excludes
additional sensor noise, clipping and quantisation. As gain tends to zero
the recovered vector also shrinks.

[Lean proof](RankBias.lean) · Run `atlas/check-rank-bias.sh` to check the
nine theorems and their axiom dependencies.
