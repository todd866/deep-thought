# Can Bob change columns to compensate for late feedback?

In the [four-sign game](SQUARE_ACCESS.md) the answer is no within the following measurement family. Take the sign law proportional to 1+c s₁s₂s₃s₄, with |c| ≤ 1. Alice holds blocks 12 and 34. Within each block she may read its computational parity and choose any real projective measurement of the remaining two-dimensional space. Neither block may depend on the other block's measurement outcome. Both parity labels may be known first. Bob measures each of his four qubits in X or Z, choosing any pattern for each column before seeing outcomes. Both may use shared randomness and arbitrary local processing of all results.

**Every joint answer distribution in this family has a classical simulation.** The optimal magic-square score is 8/9 even when both redesign their replies. At |c| = 1 one timely sign between Alice's blocks permits at least (7+√2)/9 with Bob still in the same family. This separates the timing rules after replanning. The [general measurement proof](SQUARE_POVM.md) extends this to arbitrary finite-outcome block POVMs for Alice. Tilted bases on Bob's side remain open.

## Reduce Bob's sixteen patterns to two records

The [density expansion](SQUARE_CONJUGATE.md) has a diagonal part, a uniform matching computational word, and a transverse part involving X or Y on every site. Bob's real X/Z settings see only one transverse term, c times YYYY against XXXX in normalized Pauli coordinates. As soon as Bob measures any Z this term disappears. Then he can read the Z positions from the matching word and supply independent fair bits elsewhere. With all X only the product R of Bob's four signs can be correlated with Alice. Fill in his four signs uniformly given R.

Fix the two parity labels. In each sector use Z on the first qubit of the block as logical Z and YY as logical X. They anticommute and square to identity. The labels are uniform. The two remaining logical word bits i,j are independent fair signs. We seek a simulation with R fair and independent of the whole word, shared across every setting. Alice's two real axes have coordinates (x,u) and (y,v) along logical Z,X, respectively. Trivial measurements can be refined and ignored. For her outcomes a,b the required laws given the computational word or given R are

$$d_{ab}(i,j)=(1+a x i)(1+b y j)/4,\qquad
p_{ab}(R)=1/4+R t_{ab},\qquad t_{ab}=abcuv/4.$$

The second formula follows by projecting YYYY into the two sectors. The transverse term commutes with the parity projections and the YY factors have zero trace there. The same hidden word and R must work for every row.

## Complete the two laws jointly

For fixed row and sector route 1/2 unit from each word to answers along edges of capacities d. Answer h needs 1/2+2tₕ. A flow F gives Alice's conditional law 2F when R=+1 and 2(d−F) when R=−1. Averaging recovers both required laws. Independent local random tapes implement each row.

For any subset H of answers write d_H and t_H for sums over H. The flow cut condition is

$$|H|/2+2t_H ≤ \sum_{i,j}\min(1/2,d_H(i,j)).$$

Indeed for a fixed set of answers on the sink side, each word can be placed on the cheaper side of the cut. Taking also the complementary subset and using the sign function f equal to +1 on H and −1 elsewhere, the conditions reduce to

$$\mathbb E_{i,j}|\sum_h f(h)d_h(i,j)| + |\sum_h f(h)t_h| ≤ 1.$$

Check the sixteen functions up to relabelling. Constants and single signs have zero transverse term. For parity the bound is |xy|+|uv| ≤ 1 by Cauchy–Schwarz. For a single exceptional answer let X=|x|, Y=|y|. The first term is max(1/2,(1+X)(1+Y)/4), since at most one of the four probabilities for that answer exceeds 1/2 and they sum to one. The second is at most |uv|/2. Use 2|uv| ≤ 2−X²−Y² and

$$4−(1+X)(1+Y)−(2−X²−Y²)
=((1−X)^2+(1−Y)^2+(X−Y)^2)/2 ≥ 0.$$

Every cut therefore passes. This proves the simulation and the [classical ceiling](SquareLocal.lean). A strategy ignoring the state attains it.

## Where the argument breaks

With feedback Alice can measure (3Z+4XX)/5 in logical coordinates by reading the second logical X first. At c=1 the binary sign has diagonal absolute mean 3/5 and transverse coefficient 4/5. Their sum violates the cut. The [earlier strategy](SQUARE_ACCESS.md) gives a game advantage directly, independently of this failure of the simulation.

The [rational flow solver](square_blockflow.py) constructs both conditional tables. [Tests](test_square_blockflow.py) check nonnegativity and both marginals, all sixteen cuts on a rational grid and the feedback obstruction. The continuous argument is a written proof.
