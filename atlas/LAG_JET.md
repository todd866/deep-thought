# What survives a zero reading?

Start at zero and update the state by multiplying it by 1−h and adding the next input. Replay the same five inputs (x, y, −x, −y, 0) while varying the leakage h. At zero leakage all histories give zero. What does a small leak reveal?

The exact final reading is

    F(h) = a h + b h² − (4x+y) h³ + x h⁴
    a = −2(x+y)       b = 5x+3y.

Every history with y = −x also has zero slope. Its response is x h²(1−h)(2−h). For example, doubling x doubles the signal while leaving the order of vanishing unchanged for nonzero x.

For the full family the first two coefficients recover both inputs.

    x = (2b+3a)/4      y = (−2b−5a)/4

This requires access to the signed response curve or its exact coefficients. A single endpoint observation cannot supply them. A quadratic signal can fall below a fixed noise floor as leakage approaches zero. The result concerns a prescribed family of histories and makes no claim about biological measurements.

[OpenAI's proposed BSD proof](https://github.com/openai/math/tree/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026), Theorems 1.2 and 1.3, inspired the question of what vanishing implies in each direction. This independent polynomial calculation uses no conjecture.

Run `sh atlas/check-lag-jet.sh` to verify [the four Lean theorems](LagJet.lean).
