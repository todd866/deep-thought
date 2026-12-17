# Any finite filtration of reader groups at the same optimal echo

Take the [partial export experiment](SQUARE_EXPORT.md) with one encoder and a finite nonempty audience. The encoder can prepare a joint state across all recipients. Each group $S$ can measure its subsystems together. Write $D(S)$ for twice its best probability of guessing the fair bit minus one. Fix $D(∅)=0$ and require $D(S)≤D(T)$ whenever $S⊆T$. Let $D_*$ be the full audience's advantage.

**Every such profile with $D_*≤d$ attains the same best echo as a single recipient at $D_*$.** The encoder needs no discarded register. The local dimensions can be large. Here $d$ is the encoder's original advantage. The upper bound follows immediately by treating the entire audience as one recipient. The construction below attains it.

## Encoding a logical bit

For $D_*>0$, put $q(S)=D(S)/D_*$. We construct orthogonal pure codewords $C_0,C_1$ whose reductions to $S$ have trace distance $q(S)$. For zero advantage everywhere simply leave the output blank.

First let $q$ be binary. For each minimal winning group $A$, prepare the equal positive superposition of all bit strings on $A$ with parity $b$, handing one qubit to each member. Take the tensor product over groups to obtain $C_b$. The full group always wins, so there is at least one factor. Any winning group can measure a complete factor and read its parity. For a losing group and each factor, flipping one missing qubit exchanges the parity states. The product of those flips acts entirely on the complement, so the two reduced density matrices agree, including their off-diagonal entries. This is a coherent version of the [classical sharing construction](SQUARE_READERS.md). It shares a binary label. For the distinction from sharing an arbitrary unknown qubit and the corresponding no-cloning constraint, see [Gottesman](https://arxiv.org/abs/quant-ph/9910067).

For a general profile, partition $(0,1]$ at the distinct values of $q$. On interval $k$ of length $w_k$, let the winners be those with $q(S)$ at least its right endpoint. Write $C_{bk}$ for the binary codewords above, padding unused slots with zeros. Prepare

$$C_b=\sum_k\sqrt{w_k}\,|k⟩^{⊗ n} C_{bk}.$$

Every nonempty proper group loses the cross terms between levels because a missing recipient holds an orthogonal flag. It retains a flag of its own, so the trace distance is the sum of the weights of its winning levels, exactly $q(S)$. The full group retains the cross terms but the two global codewords are orthogonal. The empty group has no information.

## Why the entire frontier survives

Apply the isometry $|b⟩↦C_b$ to the optimal one-qubit export. It preserves both the branch overlaps and the echo. In the common measurement basis the difference of the original exported density matrices is $D_* Z$. After encoding and restricting to $S$ it becomes $D_*$ times the difference of the reduced codeword projectors. Hence every group receives exactly its prescribed advantage. The optimal export parameter can vary with the desired full advantage while keeping this isometry fixed for a fixed normalised profile.

The same single-recipient upper bound even permits an encoder that disturbs its view. To see the scope, dilate a local channel to an isometry $W$ on the view, initially independent ancillas included, returning the target for the prescribed inverse. Keep all other output systems in the dilation. For paired views $l,r$ and target flip $F$, compare $W|l⟩$ and $F W|r⟩$. Their real overlap contributes to the echo, since the opposite initial view gives its complex conjugate. Their reductions to the exported systems equal the outputs for the two views because $F$ acts on the returned target only. Every measurement on the export is available on the full vectors, so the same two-vector bound applies term by term. This assumes a classical initial mixture, no access to the player control, no other interactions and no postselection.

## Topology at fixed score

At each threshold $λ$ the family $K_λ=\{S:D(S)≤λ\}$ is a simplicial complex. Conversely any increasing finite filtration on a finite audience starting with the empty face at zero and eventually containing the full simplex can be encoded by taking $D(S)$ to be each face's entry value, rescaled to the available range. Use positive $d$ and a positive final entry value for a nontrivial filtration. Thus even the entire optimal echo curve at a fixed normalised profile cannot recover the topology.

For four recipients and a perfect encoder, take $D_*=3/5$. Assign zero advantage to groups of size at most two and $3/5$ to all larger groups. At threshold zero the complete graph on four vertices has three independent cycles. Give just one triple zero advantage too and one cycle is filled. Giving all triples zero advantage produces the boundary of a tetrahedron with a two-dimensional hole. All three preparations have optimal visibility $4/5$ and score $43/45$. This topology describes access to the record. It gives no spatial dimension for the underlying physics.

[Exact tests](test_square_audience.py) compare full reduced matrices on losing groups, check winning supports and verify the three topologies by binary boundary ranks.

[Restricting each reader to one qubit](SQUARE_VETO.md) excludes the single filled triangle under the exact distance conditions. The other two examples still fit.
