# A clock can produce the signal that protects its own rule

[Lean](SelfWiredClock.lean) · [Exact audit](check_self_wired_clock.py) · [Underlying model](FIVE_WIRE_RELAY.md) · [Reproduce](#reproduce)

The [five-wire relay](FIVE_WIRE_RELAY.md) let one population influence
what another learned. Here there is **one population**. Each time it
uses its own current answer to shape the observations on which it
will judge its next change of wiring.

A clock can form from a random wiring and keep the same rule for a
billion encounters while every connection turns over. Replace the
answer it feeds back with a fresh fair bit. The probability that
the installed rule survives even 4,096 encounters without interruption
is then below **one in 100 billion**.

For one of the possible clocks, every set of four control wires has
exactly the same distribution before and after the cut. The difference
that keeps it running is a relationship across all five.

## The change to the machine

Use the [receiver and its two mixing weights](FIVE_WIRE_RELAY.md#how-the-observations-form)
from the relay. The permutation of 16 addresses has balanced output F.
At the start of each encounter draw an independent fair four-bit U.
Hold the following five controls for that encounter only.

    (U₁, U₂, U₃, U₄, F(U))

Each of the 32 million observations chooses one of the five positions
independently with replacement. Zero sets the pair collision weight to
125 and one sets it to 2500. The single-site weight is 1 and the
delivery weight is 100. Each observation starts with four independent
thermally biased bits. Single-site and pair flips yield a displacement
D. Take an independent uniform address X and form Y = X XOR D.

Try exchanging two uniformly chosen distinct addresses. Keep the
exchange if the new rule agrees on at least as many pairs (X,Y) as
the old one. On acceptance, apply the same exchange to both addresses
of every spent pair. No comparison tests the period, measures parity,
or checks whether a rule has already formed. The population needs
no external teacher or change of regime.

The feedback is causal. The **old** wiring selects preparation, then
the comparison may change the wiring. In reverse, undo the comparison
to recover the old wiring and probes, regenerate the controls from the
old wiring and retained U, and invert preparation. This is a permutation
on the full state with retained auxiliary wires. The Lean theorem
`recover` proves this composition for any invertible conditional
preparation and subsequent permutation. The [relay](FIVE_WIRE_RELAY.md)
gives the component operations, finite tape cutoff and heat accounting.

## Why the answer matters

Write j for the number of ones among the five controls. The
[swap calculation](FIVE_WIRE_RELAY.md#why-the-two-histories-separate)
gives two ways to escape an installed rule in the population score.

* To escape parity or its inverse, an improving swap needs j = 0.
  This requires U = 0000 and F(0000) = 0.
* To escape a single input or its inverse, an improving swap needs j = 5.
  This requires U = 1111 and F(1111) = 1.

Inverted parity answers one on 0000. An inverted input answers zero
on 1111. **Each prevents the very batch that would let a rival
displace it.** The other output conventions permit the corresponding
escape. This is how the system selects the sign of the rule. The full
finite calculation below checks arrival from every starting wiring.

| Persistent output | Forbidden extreme | First common return of the five-bit register |
|---|---|---:|
| Inverted parity | All zero | 6 net heat units |
| Inverted first or fourth input | All one | 21 net heat units |
| Inverted second or third input | All one | 31 net heat units |

These are permutation orders. [Individual orbits](FIVE_WIRE_RELAY.md#from-a-selected-rule-to-a-period)
can be shorter. With inverted parity the register toggles a separate
payload bit after six net units for every starting seed. The learned
rule thus both helps preserve itself and acts on another degree of
freedom.

## Same starting state, different histories

Start with the first input as the answer, using exactly the same
initial wiring in every run. By encounter 500, the probability of
being in an inverted single-input rule exceeds **2.35%** and the
probability of inverted parity exceeds **3.40%**. These are separate
lower bounds. The procedure deliberately treats many comparisons
as potentially hostile, so these numbers need not approximate the
actual frequencies.

From a uniform initial permutation those lower bounds are 7.0% and
3.9% respectively. From *any* starting permutation, by encounter
256,000 the population has acquired one of the five protected rules
and retains that particular rule for a further billion encounters,
with joint failure probability below **3 × 10⁻¹³**. The same guarantee
includes at least 31 net heat units per encounter during that billion
and a changed destination at every address in every consecutive
window of 1,024 encounters.

This budget is sufficient. The least cost remains open. Expected heat transferred per encounter is 32 million
units. Fresh baths, grouping, feedback routing, the shift law and
an ordering of encounters are supplied. Nothing here establishes
indefinite retention, a clock in seconds or a thermodynamic law
for an isolated universe.

## Cut only the feedback

Begin with any protected rule and give both versions a fresh independent
fair bit each encounter. One leaves it unused. The other substitutes it
for F(U) throughout that encounter. Retain the bit, preserving
reversibility. Couple the thermal tapes identically. The heat paths
are exactly the same. This does not equate the work of the apparatus.

With feedback, the probability of losing the installed rule over the
next billion encounters is at most 10⁹ ε for the ε below. After the cut
each extreme occurs with probability 1/32. At all zero, 32 of the
120 proposals give a decisive escape from inverted parity. At all one,
24 of 120 give one from an inverted input. As long as the original rule
survives, the conditional escape chance in the ideal comparison process
is at least 1/160. Hence

    Pr(no rule change in 4096 encounters after cut)
        ≤ (159/160)^4096 + 4096 ε < 10⁻¹¹.

This is a first-exit result. A later return remains possible.

For inverted parity the intact controls are uniform on the sixteen
odd words. Cutting gives uniform controls on all 32 words. Omitting
any one position makes these distributions identical. The same applies
to any four fresh probe observations in an encounter, before a decision
is made and without conditioning on its outcome. The inverted single-input
rule already has a visible two-wire dependence. The five-wire invisibility
claim applies only to the parity branch.

## Why the arrival estimate covers every wiring

The output row suffices for this calculation. The rest of the
permutation and the register never affect a comparison given that row.
A permutation of the four input positions preserves the collision law,
the counts of ones in the control, and the uniform proposal law. It
carries every swap to a swap with the same score difference. We may
therefore group the 12,870 balanced rows into **730 orbits** for the
learning calculation. We retain output sign. Positions can have
different roles in the register, so we use the actual input position
when computing the clock period.

The [audit](check_self_wired_clock.py) enumerates these orbits, including
all four inverted inputs and the single inverted parity row. For each
representative f it counts how many of the sixteen inputs give each j.
This distribution depends on f and is recomputed for each row.
Every swap between opposite outputs is considered once. The other 56
proposals hold the rule. For each swap the audit uses the exact mixture
score at each j from the relay.

As in the [relay's finite argument](FIVE_WIRE_RELAY.md#how-the-finite-guarantee-is-checked),
take the auxiliary process that forces the better decision at absolute
correlation gaps ≥ 1/500. Allow either decision at all smaller gaps.
For a target set start its value at one and all others at zero. For
each of the 1,920 equally likely address-proposal and control-input
combinations take the next value of the forced destination, or the
smaller of the two possible values when unresolved. Average and round
down to billionths. The recursion is a lower bound by induction even
under history-dependent decisions within the unresolved gaps.

| Target at encounter 500 | Worst starting row | Initial first input | Uniform initial wiring |
|---|---:|---:|---:|
| Either protected class | 0.055865038 | 0.099673241 | >0.169 |
| Inverted single input | 0 | 0.023599457 | >0.070 |
| Inverted parity | 0 | 0.034009938 | >0.039 |

The zeros occur because the other protected class is absorbing in
the auxiliary process. For the actual process subtract at most 500 ε
from these auxiliary bounds. Conditional on the old wiring, control
input and proposed swap, each probe still has independent fresh
randomness. Thus the relay's coupling applies with the same per-step
bound on a wrong decisive vote or an exhausted label tape,

    ε = 2⁻⁹⁰ + 32,000,000 · 2⁻¹²⁸.

The first column gives a lower bound above 11/200 per 500 encounters
for reaching either class. Apply it conditionally over 512 blocks.
At each target, all rule-changing proposals have gap at most −1/500
for every possible self-generated j. Proposals within an output class
still succeed. With H = 10⁹ the total failure bound, including heat
and turnover as in the relay, is

    (189/200)^512 + (256000+H) ε + H · 2⁻⁹⁶ + 16H (113/120)^1024
      < 3 × 10⁻¹³.

The finite experiment supports a specific form of memory. A rule
shapes what the population can experience next. That change in its
experience helps the rule survive changes to every connection.

## Reproduce

From the repository root use Python 3.10+ and a built project with
Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
python3 -B atlas/check_five_wire_relay.py
python3 -B atlas/check_self_wired_clock.py
sh atlas/check-five-wire-relay.sh /path/to/mathlib4
sh atlas/check-self-wired-clock.sh /path/to/mathlib4
```

Nine additional Lean theorems check the inversion, endpoint criteria
and numerical implications of the counts. The earlier 19 checks cover
the shared calculation and register actions. The orbit enumeration
and finite probability recursion are exact Python calculations.
The coupling and composition arguments are in prose. AI assisted
the construction, proof scripts and writing. No priority or empirical
claim is made.
