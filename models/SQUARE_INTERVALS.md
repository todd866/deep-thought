# Contradictions that survive measurement tolerance

The [network model](SQUARE_NETWORK.md) predicts positive products $m_i m_j$. Give the detector a closed positive interval $[L_e,U_e]$ for each measured pair. A repeated label in a row bounds $m_i^2$. Repeated rows are allowed. The [solver](square_intervals.py) returns either an exact assignment of squared means or two lists of row indices explaining the contradiction. The verifier checks either answer directly without replaying the search.

## A conflict invisible on each triangle

Take triangles $abc$ and $def$ with each internal product measured as $1/4$. Connect $c$ to $d$ with product $1/5$. Give each measurement relative tolerance $e$, so a reading $p$ permits $[p(1-e),p(1+e)]$.

Each triangle works alone. Removing any one of the seven rows makes the rest feasible even at zero tolerance. If the bridge is removed, all means can be $1/2$. If a triangle edge is removed the intact triangle fixes the adjoining mean, and the bridge and remaining tree edges determine all others by division.

Yet the following two products must agree whenever the whole network fits.

$$p_{ab}\,p_{cd}^2\,p_{ef}=p_{bc}\,p_{ca}\,p_{fd}\,p_{de}.$$

Every vertex has the same multiplicity on each side. The bridge appears twice although it belongs to no simple cycle. The left upper bound divided by the right lower bound is $(4/5)^2((1+e)/(1-e))^4$. Thus the necessary threshold is

$$e\ge\frac{\sqrt5-2}{\sqrt5+2}=9-4\sqrt5\approx5.572809\%.$$

It is sufficient. Set $m_c^2=m_d^2=(1+e)/5$ and the four other squares to $(1+e)/4$. The cross products inside each triangle clear the lower bound exactly at the threshold. At 5% the contradiction survives. At 6% the displayed assignment fits.

Run the 5% example from the repository root.

~~~sh
python3 -B models/square_intervals.py <<'JSON'
[["a","b","0.2375","0.2625"],["b","c","0.2375","0.2625"],
 ["c","a","0.2375","0.2625"],["c","d","0.19","0.21"],
 ["d","e","0.2375","0.2625"],["e","f","0.2375","0.2625"],
 ["f","d","0.2375","0.2625"]]
JSON
~~~

The receipt uses zero-based upper rows 0,3,5,3 and lower rows 1,2,6,4. Order within either list is irrelevant. Use integers or quoted decimal or fraction strings. The Python function `threshold(rows, bits)` brackets the least additional relative tolerance to within $2^{-\mathrm{bits}}$, giving both receipts unless the original input already fits.

## Why the detector is complete for positive product intervals

Give each vertex two copies $i^+,i^-$. A directed arc $u\to v$ with factor $c$ requires $D_v\le cD_u$. An upper endpoint adds $i^-\to j^+$ and $j^-\to i^+$ with factor $U_e$. A lower endpoint adds both reverse arcs with factor $1/L_e$.

Any solution gives potentials $D_{i^+}=m_i,D_{i^-}=1/m_i$. Conversely positive potentials give rational squares $s_i=D_{i^+}/D_{i^-}$ when the potentials are rational. Multiplying the two inequalities for each endpoint proves $L_e^2\le s_i s_j\le U_e^2$. The verifier checks these inequalities and positivity.

The solver runs multiplicative Bellman–Ford with all initial potentials one. If no cycle has product below one, removing a cycle never increases a path product. Minimum products are then attained on simple paths, so after at most one fewer passes than vertices the potentials satisfy every inequality. A further strict improvement forces a contracting cycle. Following the last predecessor links recovers one. Each cycle alternates upper and lower arcs. At each signed vertex an upper occurrence and a lower occurrence cancel. A product below one therefore supplies exactly the two lists checked by the verifier. The search checks its own receipt before returning.

## Scope

This is feasibility of positive products inside the supplied intervals. Statistical coverage, independence of banks, drift alignment and physical realisability of the full word laws require separate checks. The tolerance is a deterministic sensitivity measure. A conflict identifies a set of incompatible assumptions and measurements without assigning blame to any one edge.

[Tests](test_square_intervals.py) cover the bridge threshold, all 256 four-cycle assignments from a small interval alphabet, inconsistent duplicate rows, disconnected components, diagonal bounds, invalid inputs and altered receipts.

[Exact optimal tolerance](SQUARE_RADIUS.md) replaces bisection with a critical measurement list and a rational powered assignment. The cutoff can have algebraic degree as large as the number of labels.
