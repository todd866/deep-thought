# A binary tape behind two constant readings

Take two [writable stacks](SILENT_STACK.md) with the same blank seed y = 1/5. Writing zero fixes the seed, so popping an empty stack yields zero and leaves it empty. The device needs no stack lengths.

The left stack starts at the left neighbour. The right stack starts under the head. The controller reads the right top through the swapped probe and selects its transition. To move right it pops the right stack and pushes the written bit on the left. To move left it replaces the right top with the written bit, then transfers the left top to the right. A stationary write just replaces the right top.

[Lean](SilentMachine.lean) checks every transition against a tape indexed by the integers. For any program and any finite initial lists padded by blanks, the device agrees with the tape machine after every finite number of steps, including the halt test. The two ordinary sensors always report (2,2) at step boundaries. A halted configuration repeats forever for this comparison.

## Even the complete record is insufficient

Fix a one-state program that halts on one and scans right on zero. It halts immediately on a leading one and runs forever on blanks. The entire ordinary observation streams coincide. Thus no predicate of those streams, even one with unlimited computational resources, classifies halting correctly on all inputs. This is an observation obstruction. The program itself is easy to analyse given its input.

## Scope

The result covers arbitrary finite binary tape transition tables by taking a finite control type. The machine uses two real plane states and a separate controller. Its controller has privileged probes and branches on their results. Individual fixed-bit writes are smooth and reversible. The assembled machine can discard information and no global smoothness or reversibility is claimed for it. The model assumes exact real storage, with the exponential precision cost quantified in SilentStack. It supplies no evidence that a particular physical system implements this controller.

Run `atlas/check-silent-machine.sh` to check the eight theorems and their axioms.
