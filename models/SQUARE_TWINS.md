# Two partially informed triples can reveal mixing

Keep [four visible qubits and the normalised difference labels](SQUARE_LEAK.md). Every pair is private. ABC and ABD retain full advantage. Let e and f be the fractions of the full advantage retained by ACD and BCD respectively.

**Pure labels realise exactly the diagonal $e=f$. Mixed labels allow the entire unit square.** In particular an imbalance certifies that the normalised positive and negative parts cannot both be pure. Pure physical branches would give pure labels. The test does not locate a hidden system or establish how the mixing arose.

## Why pure labels have equal access

Write p and q for orthogonal unit label vectors. On ABC and ABD the spin flip exchanges the reduced labels by the [odd Pauli argument](SQUARE_SPIN.md). Every single qubit is maximally mixed because the winning triples cover all sites and their one-site reductions agree. Thus p and the spin flip of q have identical reductions after discarding either C or D. Matching Schmidt vectors separately on these cuts gives

$$\bar q=U_C p=V_D p.$$

If either unitary is scalar, q is the spin flip of p up to a phase. The fourth-triple calculation applies here too. For a pure vector the four overlaps of its triple reductions with their flips sum to twice the full overlap, by the [odd-weight identity](SQUARE_STABILITY.md). All terms are nonnegative, and the full overlap vanishes here. Thus $e=f=1$.

Otherwise both two-dimensional unitaries have distinct eigenvalues. In their eigenbases the amplitude on a CD pair can be nonzero only for matching eigenvalues. Both sites are maximally mixed, so after relabelling and absorbing phases,

$$p=(u_{AB}|00⟩_{CD}+v_{AB}|11⟩_{CD})/√2$$

for unit vectors u,v. The flipped q has the same form with phases on the two terms.

There are local bases on A,B in which both u and v lie in the span of 00 and 11. Indeed their reductions on each site add to the identity. If u has distinct Schmidt weights, take its Schmidt bases. The reduced matrices for v then have the two weights interchanged on both sites, forcing the same matching of basis indices. This includes rank one. If u is maximally entangled, so is v. Put u in standard Bell form. Write v as a unitary on A applied to u and diagonalise that unitary by a basis change on A with the conjugate change on B, preserving u.

Consequently p and the flipped q are invariant under swapping A and B in these bases. The spin flip preserves this symmetry (a local change of qubit basis changes the spin flip only by an overall phase). The two partial discrimination problems therefore agree up to relabelling. This proves $e=f$.

## Constructing every point

By interchanging A and B assume $1≥e≥f≥0$. Set $β=(e-f)/2$, $α=1-β$. Use two orthogonal parity sectors $g=0,1$ on AB with weights α and β. Define

$$u_g=(|0,g⟩+|1,1-g⟩)/√2,\qquad v_g=(|0,g⟩-|1,1-g⟩)/√2.$$

Choose angles in $[0,π/2]$ with $\sin θ_0=(e+f)/(2α)$ and $θ_1=π/2$. The first sine is at most one since $e≤1$. In each sector use the two labels

$$p_g=(u_g|00⟩+e^{iθ_g}v_g|11⟩)/√2,\qquad
q_g=(v_g|00⟩+e^{-iθ_g}u_g|11⟩)/√2.$$

Mix their projectors with the same sector weights for both labels. Tracing out C or D leaves the AB parity readable, and the remaining computational bit tells which Bell sign identifies the label. Tracing out CD gives identical AB mixtures. Tracing out AB gives the same diagonal CD mixture. Every cross pair is maximally mixed.

On ACD, conditioning on the A bit a leaves a balanced two-path state on CD in each sector. Its relative phase factor is $(-1)^a e^{±iθ_g}$ for the two labels. The off-diagonal differences point in the same direction across sectors. On BCD the observed bit is $a⊕g$, reversing that direction in sector one. Thus the distances are $α\sin θ_0+β=e$ and $α\sin θ_0-β=f$. At equality $e=f$ only one sector remains, giving pure labels.

Both purities are

$$α^2+β^2=\tfrac12(1+(1-|e-f|)^2).$$

This is an attainable value, with optimality established on the diagonal and on the edges where one of e,f is one by the [one-leak theorem](SQUARE_LEAK.md). Optimality in the interior off the diagonal remains open. The [matrix tests](test_square_twins.py) check reductions and the two trace distances directly for rational phase choices.

[The parity bound](SQUARE_SECTORS.md) proves optimality whenever the labels share a block decomposition by AB parity and bounds the coherence needed for an improvement.
