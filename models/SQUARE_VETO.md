# One filled face can require a larger local state space

In the [four-reader comparison](SQUARE_AUDIENCE.md) let the entire output consist of two pure branch states on A,B,C,D. Normalise the trace distance on each group by the nonzero full distance. Require each group to have normalised distance zero or one. Call the zero groups faces. Require all pairs to be faces. The least possible maximum local dimension for three profiles is

| Zero triples | Shape of zero groups | Least maximum dimension |
|---|---|---:|
| None | Edges of the tetrahedron | 2 |
| BCD only | Edges and one filled triangle | 3 |
| All | Hollow tetrahedron | 2 |

The cost can rise when one group loses access. This result requires the indicated distances, not just the zero pattern. It applies to pure joint outputs with no missing system. For a perfect encoder the same three optimal scores of 43/45 are available at the dimensions in the table.

## Reduce to orthogonal labels

The difference of the two pure density operators is traceless of rank two. Its eigenvalues are the full trace distance and its negative. The two eigenvectors give orthogonal labels $P,Q$ whose reduced trace distances are precisely the normalised distances. Conversely, use branch vectors $(2P+Q)/√5$ and $(P+2Q)/√5$ for full distance $3/5$ and overlap $4/5$.

## The reader required by every winning group

Suppose BCD has identical reductions and A is a qubit. Since $P,Q$ purify the same state they differ by a unitary on A (match their Schmidt vectors). In its eigenbasis, orthogonality says a convex combination of two unit phases vanishes. The weights must be equal and the phases opposite. Up to a global phase,

$$P=(|0⟩u+|1⟩v)/√2,\qquad Q=(|0⟩u-|1⟩v)/√2.$$

Here $u,v$ are unit vectors on BCD. For any reader $i$ there, the distance on $Ai$ is $r_i=\|Tr_{BCD∖i}|u⟩⟨v|\|_1$, by the off-diagonal blocks of the difference. Perfect discrimination on the complementary triple to $i$ implies $Tr_{ABCD∖i}|P⟩⟨Q|=0$, hence $u_i=v_i$ for the one-site density matrices. Indeed for pure vectors, the squared Hilbert–Schmidt norm of a cross term traced over one side equals the overlap of the two density matrices on that side, by expanding in product bases. Perfect discrimination means orthogonal supports.

Now on $u⊗v$ let $F_i$ swap the two copies of site $i$. The three operators $I-F_i$ commute and are positive. Expand the expectation of their product. Each swap subset contributes the overlap of the corresponding marginals. Thus

$$0≤1-\sum_i Tr(u_i^2)+\sum_i Tr(u_{BCD∖i}v_{BCD∖i})-|⟨u,v⟩|^2.$$

Each positive pair term is the squared Hilbert–Schmidt norm of the cross term defining $r_i$, at most $r_i^2$. Each purity is at least the reciprocal of the site's dimension $m_i$. Consequently

$$\sum_i r_i^2 ≥ \sum_i 1/m_i - 1.$$

For three qubits at least one pair with A has normalised distance at least $1/√6$. This contradicts the required zero distances. Even allowing leakage on these pairs, at full distance $3/5$ one pair guesses with probability at least $1/2+3/(10√6)$ if the triple requirements stay exact. With A a qubit and all other dimensions at most three, exact privacy requires all three others to have dimension three.

## Tolerating errors on the winning triples

Keep BCD exactly private and A a qubit. Write $q_i$ for the normalised distance on the triple missing $i$. In the swap expansion replace the single-site purity with

$$Tr(u_i v_i)=Tr(((u_i+v_i)/2)^2)-Tr(((u_i-v_i)/2)^2)≥1/m_i-(1-q_i^2).$$

Indeed the second term is the overlap of the triple reductions of P and Q by the same cross-term identity. For any two density matrices, their overlap is at most one minus their squared trace distance. To see this, decompose each into a mixture of pure states. Convexity of squared trace distance bounds it by the independent weighted average of the pure-pair values, each one minus the pure-pair overlap. Averaging overlaps gives the mixed overlap exactly.

Hence qubit data must satisfy $\sum_i(r_i^2+1-q_i^2)≥1/2$. If all three $q_i≥99/100$, one $r_i$ has square at least $1/6-199/10000$. This certificate still requires exact privacy of BCD. It is a model bound on true distances, not a significance test on empirical guesses.

## Constructions

For the middle row use A as above with $u,v$ the equal superpositions on the respective ternary strings

    000 111 222
    012 120 201

Each site is uniform under both and every pair of sites has disjoint computational supports across the two lines. Thus all $r_i$ vanish and the complementary triples perfectly distinguish the signs. This uses the [Cleve–Gottesman–Lo threshold code](https://arxiv.org/abs/quant-ph/9901025) restricted to two basis labels. For the hollow surface use the two signs of the four-qubit GHZ state.

For the edges use equal magnitudes on all four-bit strings. At string $abcd$ use sign $(-1)^{ab+ad+bc}$ for P and multiply by $(-1)^{a+b}$ for Q. [Exact matrix checks](test_square_veto.py) trace every subset for all three constructions, comparing the reduced matrices on zero groups and verifying orthogonal support on every winning group. Since full discrimination requires at least one nontrivial system, these examples and the bound give the stated minima.

[The noisy dimension test](SQUARE_SHADOW.md) allows errors on every group, removes the dimension restriction on A and gives a version using two-copy overlaps.
