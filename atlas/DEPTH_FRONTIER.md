# How far must a hidden difference travel?

In a complete tree of D phase levels, suppose the two configurations
agree below the first m levels. They can differ in any number of slots
within those levels. Use Euclidean chord distance for the input phases
and Euclidean distance for the encoded readings.

**The sharp ratio of output distance to input distance is (2ᵐ−1)/2ᴰ**
for 1 ≤ m ≤ D. Even a difference spread across every accessible phase
cannot beat one well-placed difference of the same size.

[Lean](DepthFrontier.lean) proves the squared bound by recursion in
`restricted` with incoming values zero and δ = 1. Each shared subtree
attenuates incoming differences by half per level. Within the accessible
levels the proof also bounds the radii on which angular changes act.
`attain` gives equality with opposite signs at the leftmost node of
level m and every other phase +1.

## A local intervention budget

Start with the [known root pair](ROOT_ROUTE.md). In b parent-child
exchanges the differing phase can descend at most b edges. Moving down
the left edge each time attains the bound with m = b+1. Each exchange
is reversible. The path argument is elementary and tested separately
from the Lean geometry. This transports the difference without having
to implement an endpoint transposition on arbitrary inputs.

For D = 10 and the same unbiased two-point sensor the best single
report accuracy is 1/2 + (2ᵇ⁺¹−1)/2048.

| Exchanges | Best accuracy |
|---:|---:|
| 0 | 50.049% |
| 5 | 53.076% |
| 7 | 62.451% |
| 8 | 74.951% |
| 9 | 99.951% |

For any D, `below` proves squared separation strictly below one if the
deepest phase level is shared and input distance is two. That puts
single-report accuracy below 75%. Reaching 75% therefore requires D−1
exchanges and the leftmost path suffices. This is a count of local
operations in a particular geometry, with no assumption about energy
or elapsed physical time.

Run `sh atlas/check-depth-frontier.sh` and
`sh atlas/check-tests.sh -p test_depth_frontier.py`.
