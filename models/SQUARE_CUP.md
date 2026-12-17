# Two phase fields can write a sign that one winding rule misses

The [scalar winding obstruction](SQUARE_SLAB.md) concerns summing vortices on a closed surface. A different local rule couples two fields by their crossings. On a periodic square layer it gives a negative sign exactly when their winding vectors are independent modulo two. With independent fair winding bits this happens with probability 3/8. Increasing the number of fields can make the distribution arbitrarily close to fair while the sign on a single run never settles.

## A local crossing rule

Use turns for phase. On each positively oriented edge take the difference of endpoint representatives minus the nearest signed increment in [−1/2,1/2). Reduce the resulting integer carry modulo two. Assume zero winding around every elementary square for each field, so the carries sum to zero around the square. For instance use the sum modulo one of a phase profile on each coordinate ring. Repeat this pair of fields unchanged at every height. These are strong spatial correlations.

Write a and b for the two carry fields. At a vertex v give its horizontal face the bit

$$c(v)=a_x(v)b_y(v+e_x)+a_y(v)b_x(v+e_y) \pmod 2.$$

This is a cubical cup product. The two terms follow the two paths to the opposite corner. Bits on vertical faces are zero. Every cube has zero boundary sum because its two horizontal bits agree.

Let Xₐ and Yₐ be sums of a around horizontal and vertical coordinate rings in the layer, and similarly for b. The layer sum is

$$\sum_v c(v)=X_a Y_b + Y_a X_b \pmod 2.$$

Here is a direct proof. A flat field differs from its two straight seam representatives by a vertex gradient. Subtract the two seams to eliminate the periods and sum along paths from a base point. Exchanging neighbouring steps preserves the sum by square closure, while whole coordinate circuits contribute zero. This gives a well-defined vertex potential. Adding a gradient of f to a changes the face bit by the boundary sum of the edge values f(start)·b(edge), by closure of b. Adding one to b works with a(edge)·f(end). Both changes vanish on summing the layer. On the straight seams only the two transverse intersections contribute, giving the formula. In particular using the same field twice gives zero.

To reproduce the [masked code](SQUARE_MEMBRANE.md), multiply each face sign by independent fair edge masks around its boundary, sharing each mask across incident faces. Conditional on the layer sum, this gives exactly the target sector law. Toggling the column of horizontal edges shared by two neighbouring stacks of faces, at every height, flips those two stacks while vertical faces cancel in pairs. Move all active stacks to one column this way. Such fixed toggles preserve the uniform mask law. Thus the sector bias is undetectable on any patch unable to distinguish sectors, while the exact full sign array retains it. The claim concerns the hidden array before sampling noise.

## Where the winding bits come from

A ring with phases (0,U,1/2,3/4) has odd winding for 0 < U < 1/2 and even winding for 1/2 < U < 1. Choose U uniformly and independently per field and direction. Repeating the final value pads longer rings. Adding a common rotation preserves winding, so the profiles may oscillate reversibly. Producing these profiles and replicating them across layers is assumed. The [communication bound](SQUARE_SLAB.md) still applies to their formation from local independent inputs.

## More dimensions and the missing limit

For n fields let X,Y be independent uniform binary winding vectors. Select pairs by a fixed symmetric zero-diagonal binary matrix M, using each unordered pair once. The XOR of their layer bits is XᵀMY. Conditional on X it is fair unless XᵀM vanishes, when it is zero. If M has binary rank r, the chance of the negative sector is therefore (1−2^(−r))/2. This is also why adding redundant fields need not help.

For m disjoint pairs the rank is 2m. The exact array law is at total variation distance 4^(−m)/2 from the fair target since the two masked sectors have disjoint supports. Yet on one infinite sequence of independent pairs the sign changes with probability 3/8 at every extension by one pair. Successive signs fail the Cauchy condition in probability. They flip infinitely often almost surely by independence. A limiting histogram alone cannot define a persistent record.

A different rule inspects consecutive pairs until their two X bits are not both zero. Keep only that pair's crossing bit. The expected wait is 4/3 pairs and the chance of still waiting after m pairs is 4^(−m). The selected Y bits are independent of the decision and the retained sign is exactly fair. It stays fixed as more pairs arrive, assuming earlier windings persist. This selector requires global winding access and an unbounded worst-case wait. It supplies a mechanism to test, with no claim that real oscillators implement the selector or favour a particular spatial dimension.

[Code](square_cup.py) and [tests](test_square_cup.py) check all pairs of flat binary fields on a 2 by 2 layer, all alternating matrices through four fields, all 512 stack patterns on a 3 by 3 layer, and finite selection laws. The infinite-sequence and general layer arguments are written proofs.

[Local winding recovery and reversible storage](SQUARE_LATCH.md) separate the time to obtain a sign from the state needed to retain it.
