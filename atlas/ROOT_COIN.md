# How many independent reports reveal the root?

Take the [opposite root states](ROOT_PROBES.md) of a complete tree with
N leaves and N−1 phases, with equal prior probabilities. Their encoded
distance is 2/N after any common rotation.

Replace worst-case errors with the following **specific random sensor**.
For each probe let x and y be the two noiseless readings. From their
midpoint report one of the two points a unit distance along the line
towards x or y. Choose the correct direction with probability (1+1/N)/2.
Draw each sign independently conditional on the true state. The report
has the correct mean. Its two possible values are two units apart.

**Reaching 75% accuracy requires at least N²/4 reports, and 3N² reports
suffice with an optimal decision rule.** These bounds apply even when
each rotation depends on all earlier observations. For N = 1,024 this
puts the minimum between 262,144 and 3,145,728 reports.

## Why feedback leaves the error unchanged

Knowing the probe, one can distinguish its two possible reports exactly.
Starting from the known controller state, recover the first sign, advance
the controller and repeat. Conversely the signs determine the reports.
Lean proves that every deterministic adaptive policy has exactly the
same optimal error as direct access to the sign sequence.

Write E for the smallest error probability after t reports. Summing the
smaller likelihood for each word and dividing by two gives E. The product
of the two likelihoods is constant across words. Cauchy–Schwarz gives

    4 E² ≤ (1 − 1/N²)ᵗ ≤ 4 E (1 − E).

The bounds on sample count follow by elementary power estimates. Exact
binomial calculations at t = N² give about 84.13% accuracy for N = 16
and 32. The constants in the 75% bounds are conservative.

The sensor uses the known pair of candidates. Its random error lies along
their separation, and the rotation does not change its sign probabilities.
The result is specific to this observation model. In particular, unbiased
noise alone does not imply quadratic sample cost. The earlier adversarial
threshold uses a different error magnitude and dependence structure.

[Lean proofs](RootCoin.lean) · [Exact checks](test_root_coin.py).
Run `sh atlas/check-root-coin.sh` and `sh atlas/check-tests.sh -p test_root_coin.py`.
