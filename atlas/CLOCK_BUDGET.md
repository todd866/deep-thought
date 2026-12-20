# When a finite run of clock tests can mislead

[Clock orbit](CLOCK_ORBIT.md) allows arbitrarily large changes of time origin.
Here the allowed shift at scale N is at most 4ᴺ in either direction.
The target is a bank of unit phases q. The reference starts every mode at 1.
Both produce one real signal with amplitudes 2⁻ʲ and periods 2·4ʲ.

## Test and result

At scale N ask whether **one** allowed shift makes all 2N+25 readings agree
to within 2⁻ᴺ/2048. Read at zero and at 4ᵏ/2 and 4ᵏ for 0 ≤ k < N+12.
The shift may change between scales. This is a finite set of signal
constraints with a continuous search over shifts. It assumes exact access
to the two traces, including the shifted reference.

[ClockBudget.lean](ClockBudget.lean) proves three distinctions.

* **Eventual agreement is exact.** A single real shift aligns every mode
  if and only if the test passes at all sufficiently large scales
  (`criterion`). Thus a configuration off the orbit must fail infinitely often.
* **No finite streak suffices.** For any K, a configuration off the orbit
  passes every test from 0 through K, even with the same zero shift
  (`delayed`). Translate the one-third-turn example back by a shift matching
  its first K+14 modes. The remaining modes carry too little amplitude to
  fail these tests. Translating it back cannot put it on the orbit.
* **Some configurations fail every time.** The unshifted one-third-turn
  example fails at every scale (`thirdFails`). Yet every compatible phase
  chain qⱼ = qⱼ₊₁⁴ admits a shift within budget keeping the entire trace
  within 4·2⁻ᴺ (`upper`). For the one-third turn, best uniform error therefore
  scales as the inverse square root of the shift budget on these scales.
  The constants are loose. The shift budget is distinct from measurement duration.

## Why a finite test can constrain the infinite tail

The existing inversion estimate converts a pass into coefficient error at
most 30·2⁻⁽ᴺ⁺¹²⁾. Mode N+3 rotates very little under any permitted shift.
Its target phase must therefore lie within chord distance 1/4 of 1.
Passing all late tests forces this condition on the entire late tail.
The coefficient estimates also force the fourth-power relations at every
fixed index. Near 1 the fourth power expands chord distance by at least
two, so the relations force distances to shrink towards zero as the index
increases. The exact orbit criterion then supplies a single clock origin.

The test is about the specified decaying tolerances. It does not rule out
other finite tests under additional structural assumptions. A further question
is whether a single off-orbit state can have arbitrarily long passing streaks
interspersed with infinitely many failures.

Run `sh atlas/check-clock-budget.sh`, `sh atlas/check-clock-orbit.sh` and
`sh atlas/check-tests.sh -p test_clock_budget.py`. The numerical checks use
rational turns and explicit truncation allowances.
