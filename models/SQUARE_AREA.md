# Can two continuous coordinates remember the first sign forever?

Yes, from a precisely prepared line. For a fixed recorder preserving finite phase volume, the set of starts that work forever for every input has volume zero. The distinction is between the dimension of the state space and the precision of preparation.

Use the [first-sign task](SQUARE_LATCH.md). Read one symbol at a time from {wait,+,−}, leaving it unchanged. Display blank until a sign arrives, then keep displaying that first sign after every update. Include all mutable workspace in the state. Assume each symbol acts by an invertible map preserving the same probability measure μ. Displays and successful sets are measurable. No history is exported. Reversibility alone does not imply the common finite measure assumption.

## A deadline known in advance

Let B be the set of starts displaying blank. Suppose that for every word of length n, at least fraction s of B produces the entire correct display history, including intermediate times. Then

$$ (2n+1)s μ(B) ≤ 1. $$

Use the all-wait word and the 2n words consisting of waits followed by i copies of a single sign, 1 ≤ i ≤ n. The final images of the respective successful starts are disjoint. Distinct final displays separate different signs and blank. For the same sign with different run lengths, reverse the common suffix of the shorter length. One history must already display the sign while the other still displays blank. Each image has measure at least s μ(B). This proof permits time-dependent maps, and the successful starts may differ between words.

### Smooth flows approach the bound

Use a torus with x of period 2n+1 and y of period one. Use strips centred at each integer j from −n to n of half-width 1/2−ε, and restrict |y| ≤ 1/2−ε. Choose smooth periodic g(y) equal to y on this range. Choose smooth f(x) equal to one on [−1/2+ε,n+1/2−ε] and zero on the negative strips. The gaps allow smooth transitions with constant plateaux. For the positive input use the unit-time Hamiltonian flow of H=f(x)g(y). For negative input use H=−f(−x)g(y). Wait is identity.

Hamilton's equations give velocity (∂H/∂y,−∂H/∂x) with zero divergence, so each smooth flow is invertible and area preserving. On the active plateau x advances one unit in the requested direction and y stays fixed. The opposite signed strips stay fixed. The extreme strips can first be reached at tick n. Display the strip's sign, blank at strip zero, and assign other points outside the prepared rectangle nonblank displays as needed. The initial rectangle at j=0 has normalized area (1−2ε)²/(2n+1), approaching the upper bound for s=1. These designs depend on n and allow large derivatives near the gaps.

## A single recorder for all deadlines

Now fix the maps and the display independently of time. Let Bᵢ be the blank starts working for **all** words through i updates. Then

$$ μ(B) + 2∑_{i≥1} μ(Bᵢ) ≤ 1. $$

For each i send Bᵢ forward by i copies of + and independently by i copies of −. All these images are disjoint by the same suffix argument, now across deadlines because the maps and readout are fixed. As the sets Bᵢ decrease, μ(Bₙ) = o(1/n). Given a uniform blank start with μ(B)>0, the expected number of steps guaranteed against every word is at most (1−μ(B))/(2μ(B)). This is a worst-input guarantee. An average over a particular random input source is a different question.

### A fixed smooth example with long retention

Use x of period eight and y of period one. For input b = ±1 let q = 2−bx. In the active region set H = b f(q)g(y), with g(y)=y for |y| ≤ 1/4. Extend g smoothly and periodically. Take f positive on (0,9/4], cut it off smoothly before q=3 and set it to zero outside a neighbourhood of [0,9/4] inside (−1,3). Use periodic extension in x. Thus the opposite input fixes the signed region 1 ≤ bx ≤ 2. Display blank for |x| ≤ 1/4 and b on 1 ≤ bx ≤ 2. Assign the remaining regions any nonblank values.

Inside the chart, q decreases at rate f(q) and y grows by the factor f(q₀)/f(q). Indeed q′ = −f(q) and y′ = f′(q)y, so yf(q) is constant. Wait leaves the state fixed. From |x₀| ≤ 1/4 the initial q₀ lies in [7/4,9/4]. Either of these profiles takes q below one in one active step and keeps it positive for every finite time.

* For integer p ≥ 1 use f(q)=q^(p+1)/p on the indicated interval, continued smoothly through zero. Then q(t)=(q₀^(−p)+t)^(−1/p). The stretch is (1+tq₀^p)^(1+1/p).
* Use f(q)=2q² exp(−1/q) for q>0 and zero for q≤0, with the same upper cutoff. Then q(t)=1/log(exp(1/q₀)+2t). The stretch is (1+2t exp(−1/q₀))(q₀/q(t))², bounded for t ≤ n by Cₙ=(1+2n)(1+(9/4)log(1+2n))².

These bounds hold throughout the motion because only matching signs advance active time. For y₀=0 the displayed sign stays fixed forever after the first write. The flat profile also works through n for every |y₀| ≤ 1/(4Cₙ), giving normalized area at least 1/(32Cₙ). Thus one smooth device guarantees a region of order at least 1/(n log² n), while the disjointness proof excludes a uniform positive multiple of 1/n.

The cost here is sensitivity transverse to a precisely prepared line. The model supplies external input timing, a particular Hamiltonian and exact readout. It makes no claim of zero energy cost, spontaneous formation or a separate physical time.

[Calculations](square_area.py) and [tests](test_square_area.py) check finite permutations, the strip schedule on all input words through length eight, rational chart inversion for p=1, and sampled stretch factors for the flat profile. The smooth extensions, bounds and infinite-time statements are written arguments.

[Random later inputs](SQUARE_IDLE.md) separate continuous display from retrieval at a known deadline and give an exact clock-dependent prediction bound.
