# When a population can correct its own evidence

In the [four-member example](TURNOVER.md), a surviving triangle carries the
memory. If one of its links is already wrong, rebuilding can spread the
mistake. The [reversible rule](CONVENTION.md) preserves errors too.

In the same binary relationship model, a group of six can lose any member
and correct an unknown error in any one remaining link, every round. A
group of five cannot guarantee even the collective bit under those losses.
This threshold concerns this representation and the available evidence.
It is not a proposed minimum population for life.

## Why an extra member matters

Give every pair a binary relationship. In an organised population each
triangle has the same parity c. Equivalently the link from i to j has value
c XOR xᵢ XOR xⱼ. To see the converse, choose a reference member with x = 0
and infer each other x from its link to that member and c. The reconstruction
algorithm does not receive the x values or c.

Five survivors can check a link AB without using it. Call the others C,D,E.
Compare the three routes A–C–D–B, A–D–E–B and A–E–C–B. On an undamaged
route the two intermediate contributions cancel, leaving the value of AB.
The routes share no links. At most one vote can be wrong. The majority
therefore restores AB, including when AB itself was corrupted.

Every pair applies this check to the same snapshot. Each survivor then
sets its link to the newcomer to the parity of its four corrected links.
All 20 triangles again carry the original bit. The new relationships need
not reproduce those of the departed member. In the absence of damage the
same check leaves surviving links untouched. No separate error flag is used.

With four survivors, imagine all links light, then darken AB. Alternatively
start with exactly AB and CD dark, then lighten CD. The initial states carry
opposite triangle parities and leave exactly the same observation. No amount
of computation on those links can determine which history occurred. The
ambiguity persists on restriction to fewer survivors when zero or one
error is allowed.

## Scope

The population needs paths along which to compare relationships, a common
snapshot, correct local operations and a replacement opportunity. The rule
runs at every turnover. It does not decide when a turnover should occur.
The single-error guarantee presumes an organised starting group and
completion of repair before the next loss. It makes no claim of spontaneous
organisation or recovery from arbitrary corruption.

[Lean](FiveRepair.lean) verifies the three-route vote, exact restoration of
survivor links, collective persistence for arbitrary finite sequences of
losses and errors, and the four-survivor obstruction. [Tests](test_five_repair.py)
exhaust all 4,224 six-member cases and all 96 four-survivor single errors.
Each of the latter observations has two possible original graphs with
opposite memories.

Run `sh atlas/check-five-repair.sh` and
`sh atlas/check-tests.sh -p test_five_repair.py`.
