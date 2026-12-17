# How much can the register itself reveal?

Suppose an experimentalist can repeat the [magic-square write](SQUARE.md), reverse it and redesign both players' measurements. Can they tell whether the target register carries a readable bit? Even all those experiments together can leave the answer anywhere from zero information to a perfect copy.

## Two preparations, one transcript

Take a target qubit E initially independent of the players. The only interaction with E is a controlled X from Alice's first computational bit. E is otherwise idle. Compare a blank target $|0⟩$ with the maximally mixed target $I/2$. Given input bit 0 or 1, the first target ends in orthogonal states. The second ends in $I/2$ either way. Both give 7/9 in the original plan and 9/9 after a second identical gate before play.

This equivalence extends to every finite adaptive protocol on the players and their ancillas, even reusing the same E. In the X basis of E the write has two blocks. It acts as identity on the players in the plus block and Z on the control in the minus block. For each fixed transcript, each sequence of player operations and writes therefore has block diagonal Kraus operators. Tracing E kills both off-diagonal blocks. Every transcript probability depends on E only through the two initial X probabilities. Conditioning future choices on earlier outcomes preserves the argument branch by branch. A single classical random sign, drawn once and retained across writes, simulates this part of the apparatus. The players still share entanglement.

## Exact range at a given score

Write $ρ=(I+xX+yY+zZ)/2$ with $x^2+y^2+z^2≤1$. The off-diagonal coherence multiplier between the two control sectors is $Tr(ρX)=x$. The original win probability is $p=(7+2x)/9$. For equally likely computational inputs, the best probability of guessing the bit by reading E is $(1+D)/2$, where

$$D=\tfrac12\|ρ-XρX\|_1=\sqrt{y^2+z^2}.$$

Indeed the difference has eigenvalues $±D$. Projecting onto its positive eigenspace maximises the probability advantage. At fixed $x=(9p-7)/2$ the complete possible range is $0≤D≤\sqrt{1-x^2}$, attained throughout by taking $y=0,z=D$. If E is known pure only the upper endpoint remains. A purification can carry correlations unavailable to a reader of E alone. [Roszak's work on mixed environments](https://arxiv.org/abs/1912.07317) gives background on the distinction between dephasing and entanglement.

The [phase scan](SQUARE_SCAN.md) can reconstruct the effective overlaps, including those of a purification. It cannot determine which part of that purification a particular reader can access. Even a perfect echo establishes no irreversible event.

## A control that changes the inference

Allow calibrated rotations of E before the first write on fresh, identically prepared runs. A Hadamard H exposes $z$ in the score. Applying $S^{†}$ alone exposes $y$, where $S=diag(1,i)$. Call the two win probabilities $p_z,p_y$. Then

$$D=\tfrac12\sqrt{(9p_y-7)^2+(9p_z-7)^2}.$$

One extra fixed rotation and one write per run cannot suffice in general. At $x=0$ choose a nonzero vector in the yz plane orthogonal to the new measurement axis. It gives the same two scores as the origin. Two extra scores suffice, with absolute error at most $9ε/\sqrt2$ if each score has absolute error at most $ε$, by the reverse triangle inequality.

For the two example preparations H alone predicts 9/9 versus 7/9. This is a proposed control under the stated gate and preparation assumptions. It measures recoverability on E, leaving persistence and irreversibility open.

[Matrix tests](test_square_mixed.py) check all answer probabilities for the two examples, the echo, the two rotations and intermediate mixed states.

[Groups of readers](SQUARE_READERS.md) can have any monotone pattern of guessing advantages under identical player observations. A retained copy changes the echo.

[Lean](SquareMixed.lean) verifies that equal diagonal blocks give identical readouts after any finite sequence of blockwise maps followed by summing the diagonal blocks. The identification of the controlled gate and each conditional operation with this model is a written argument.
