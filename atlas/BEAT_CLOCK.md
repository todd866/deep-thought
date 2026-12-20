# Two clocks can preserve a bit that either clock loses

An initial sign z flips each tick. The observer receives its current value z(−1)ᵏ and one simultaneous reading from each of two reference oscillators. The unknown tick k lies between 0 and N inclusive, with N ≥ 1. All phases below are in turns.

The intended phase difference advances by half a turn per tick. Let c be any common phase, b a differential drift with |b| ≤ kd, and u and v two reading errors each bounded by e. Both budgets are nonnegative. Observations modulo one are

    x = c + u
    y = c + k/2 + b + v.

The Lean theorem `signSharp` proves that a single decoder recovers z for all allowed inputs exactly when

    (2N − 1)d + 4e < 1/2.

In the source N = n+1. The same condition is necessary and sufficient for identifying parity without seeing the sign. Either clock alone permits every reading at every tick when c is arbitrary.

## Why the last two ticks decide it

The difference y−x lies within kd+2e of k/2 modulo a turn. Every point of that interval is realisable, because the residual after the allowable drift can be split between the two reading errors. The theorem `eliminate` proves both directions.

Even and odd centres are half a turn apart. The largest possible sum of radii for opposite parities occurs at N and N−1. At equality those intervals touch. One common pair of readings then fits both ticks, and opposite initial signs can yield the same current sign. Below the threshold, identify which parity interval contains the difference, then undo that sign flip.

With zero drift the threshold is **strictly below 1/8 turn (45°) per reading**. At equality the pair (0, 1/4) is ambiguous. A common offset of any size cancels. Only the difference between the errors matters.

## Two irrational references

Take frequencies α and α+1/2 turns per tick, both irrational when α is irrational. Starting in phase gives c = kα and b = 0. The previous [single-clock result](REFERENCE_CLOCK.md) shows why either oscillator alone fails robust sign recovery over unbounded starting ticks. Together the difference is always zero or half a turn before measurement error. The same nearest-centre rule works for every horizon.

The sharp necessity claim allows arbitrary common phase. With known starting phases, known frequencies and a finite horizon, the absolute readings can supply extra information. This is a model of synchronised observations. It assumes the frequency relation and shared ticks, and leaves their dynamical origin open.

[Lean source](BeatClock.lean) · [Rational interval checks](test_beat_clock.py)

Run `sh atlas/check-beat-clock.sh` and `python3 -B -m unittest atlas.test_beat_clock`.
