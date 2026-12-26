# What an infinite clock can write

The [odd clock](ODD_SPECTRUM.md) never repeats as a whole. Nevertheless every finite stretch of a locally sensed record returns with bounded gaps, even after processing by a finite reversible memory. The gap bound depends on the stretch, sensor and machine. It can be very large.

## What the primes contribute

The first k clocks have joint period P = lcm(1,3,…,2k−1). Adding a clock of period q gives q/gcd(P,q) new possible joint phases per old phase. In odd order, 9 adds a factor of three, while 15 adds nothing because 3 and 5 already fix its phase. This counts distinguishable phases on one orbit. It does not count independent physical coordinates. The choice of clock family is an input.

## Local readings and finite memory

At each actual step i some finite frame determines the letter u(i) among all visits. The depth can vary without bound. The bank drives the memory without feedback. Each letter permutes the finite memory states, starting from any state. A record may be any fixed function of the letter and memory.

For a finite input prefix take the maximum of its finitely many witness depths. Every multiple of that frame period replays the prefix. The harder point is returning the memory at the same time.

Fix a prefix through k and initial state z. Call y recoverable if starting at y on the original input reaches z at some step i where the input prefix through k repeats. Include i = 0. Choose one witness per recoverable state and bound these times by B.

Whenever the input through B+k repeats at j, the permutation induced by the first j steps preserves the recoverable set. Indeed, any state sent into the set was already recoverable by appending the selected witness. Finiteness and injectivity turn that inclusion into equality. Since z is recoverable, at most B further steps restore both the desired input window and z. Determinism then replays the joint window. Any later segment is contained in a longer prefix.

Thus a visible change that permanently excludes an earlier reading is impossible here. This strengthens the [finite timer analysis](AUTO_WRITE.md) for this particular infinite driver. It uses no stationary measure.

## One exceptional reading

Toggle one bit exactly when every clock matches its initial phase. This happens only at zero. At each positive t the clock of period 2t+1 already witnesses the mismatch. At zero no finite frame can certify agreement because arbitrarily late copies of that frame fail the global test. The bit flips once and stays changed, although both available updates are permutations.

This ideal detector violates locality at a single visit. Other ways out include unbounded memory or an irreversible latch. The construction supplies no physical implementation of an infinite test and no universal claim about reversible systems.

[Lean source](LocalReturn.lean) · [Axiom check](check-local-return.sh) · [Finite checks](test_local_return.py)

[Learning from a clock](FAULT_RETURN.md) gives a consequence of local return for finite statistical readers.
