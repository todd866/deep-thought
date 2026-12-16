# What changes between two answers?

Imagine someone starting with yes, leaning toward no and coming back to yes. A record of their final answer leaves open whether they ever reconsidered. We can test this distinction in a reversible mathematical system. The analogy makes no claim about where thought occurs.

## A path that comes back

Let the carriers be a sequence of real values with the product topology. Our readout is the sign of the first value, with zero counted as yes. Add a multiple of one other value to the first. This is a continuous shear. Negating the multiplier undoes it.

Take the first value to be 1 and the other to be −2. Let the multiplier follow $4s(1-s)$ from $s=0$ to $s=1$. Compare this path with keeping both values fixed.

| Path | Start | Halfway | Finish |
|---|---:|---:|---:|
| Stay put | 1 | 1 | 1 |
| Excursion | 1 | −1 | 1 |

At the end **every carrier agrees**. An observer with access only to the final state has no experiment that can identify the route. One well placed bit during the excursion suffices. For a reversible implementation, XOR the halfway answer into a blank bit, then undo the shear on the carriers. The bit survives. Undoing the entire operation would undo the bit too.

[RecordChange](RecordChange.lean) proves continuity, reversibility and the change of verdict. Between any two distinct settings of the shear on an active carrier there is an intermediate, different state. The parameter orders a particular intervention. No global clock, elapsed duration or universal rate follows. In the [metatime interpretation](https://github.com/todd866/nine-fourths/blob/34813a65f225030198e9260efc3cade57908ab5f/guides/metatime/README.md), change can occur without an additional registration. A route that leaves no trace and has no later effect is observationally indistinguishable from staying put.

## What does measurement remove?

A question compares one carrier to a threshold. [RecordCut](RecordCut.lean) specifies two further rules for the carrier itself. Both give the same answer on the same input. Repeating that question immediately also gives the same answer.

* **Retain** leaves the value intact.
* **Erase** replaces it with the threshold plus one for yes, minus one for no. Other carriers stay as they were.

Prepare two starts that differ only at the measured site. Ask whether its value is at least zero, then whether it is at least two.

| Initial value | Retain | Erase |
|---|---|---|
| 1 | yes, no | yes, no |
| 3 | yes, yes | yes, no |

After the first erase, even a perfect reader of the resulting carriers cannot recover the original difference. This conclusion assumes no other copy is available. The ideal sign test itself is discontinuous as a map to a discrete bit.

**Where must the difference go if the whole remains reversible?** Sweep the first $n$ carriers once at threshold zero. Vary each of those inputs independently over $[1,2]$ and hold the rest at zero. The entire answer list and all resulting carriers are identical across this cube. If the combined output also includes a hidden state and determines the input, the hidden state must separate all points of the cube. If its dependence on these inputs is continuous and its space is Hausdorff, it contains a closed, topologically embedded copy of $[0,1]^n$. Saving the $n$ original values suffices on arbitrary inputs. [RecordExport](RecordExport.lean) proves both bounds. Continuity matters for the topological claim.

## A finite record and an infinite one

In this experiment the carriers have no independent drift while the questions run. The next question may depend on all previous answers.

* [RecordWindow](RecordWindow.lean) proves that every attainable finite transcript under either rule leaves an embedded copy of $\mathbb R^{\mathbb N}$ in both the compatible starts and the resulting states. Each distinct pair in that family can be separated by a later question. Only finitely many sites have been touched.
* [RecordChange.pending](RecordChange.lean) gives a stronger control. Two starts agree on the transcript and finish with the same arbitrarily long initial segment of carriers. One common shear can feed a more distant carrier into the same fixed port, yielding −1 in one case and +1 in the other. This requires a coupling to that carrier.
* [RecordLimit](RecordLimit.lean) proves that the complete infinite history of a suitable retained scan identifies every start. Enumerate every site and rational threshold. A rational lies between any two distinct values. No finite prefix suffices. Under erase, **every** such adaptive plan loses some distinction at the first write forever.

The number of spacetime coordinates locating a registration and the number of independent state variables describe different spaces. These experiments do not select three spatial dimensions or derive a physical requirement for collapse.

## An oscillator control with a constant answer

The [two-cell ring](KICKS.md) lets us test whether a repeated pattern can form without a preparer. Use $3w$ sites, each with two bits. The next first row is the current second row. The next second row is the XOR of both rows shifted one place. At every step ask whether the first row consists of three identical blocks of length $w$.

[FormSignal](FormSignal.lean) proves **two consecutive yes answers anywhere imply yes at every step, including the start**. Consecutive hits mean both rows already have the symmetry. Rotation commutes with the dynamics, and the dynamics are invertible. An isolated visit cannot turn into permanent capture. The unique stationary full state is zero, which answers yes. Every trajectory answering no forever changes on every step.

| Block width | Starts | Ever yes | Always yes | Always no |
|---:|---:|---:|---:|---:|
| 1 | 64 | 64 | 4 | 0 |
| 2 | 4,096 | 2,176 | 16 | 1,920 |
| 3 | 262,144 | 254,080 | 64 | 8,064 |
| 4 | 16,777,216 | 1,263,616 | 256 | 15,513,600 |

These counts come from [exact finite enumeration](formation_replay.py). Replace each row with its XOR against its rotation by $w$. The first projected row is zero precisely on a yes. Lean checks that this projection commutes with every step and that [each projected pair has exactly $2^{2w}$ original starts](FormCount.lean). The program traverses every cycle of projected pairs. [Tests](test_formation_replay.py) also replay every original start for widths one and two, and check row multiplicities for all four widths.

A scheduled reader can log an unending string of no answers. A device triggered only by yes makes no entries on those same paths. Whether the record grew depends on how it was written. These figures concern one chosen pattern under one reversible rule. They give no general growth law with dimension.

Run the replay from the repository root.

```sh
python3 -B models/formation_replay.py
python3 -B -m unittest models.test_formation_replay
```
