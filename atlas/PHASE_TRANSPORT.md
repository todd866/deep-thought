# A closed record can carry any return phase

The [Hopf record](PHASE_OBSTRUCTION.md) forgets a common phase. Fix a starting representative and lift each successive record by requiring the complex inner product with the previous representative to equal the positive real r = 1/√2. This restricts the allowed step size. It is a discrete example of [geometric phase](https://arxiv.org/pdf/1110.3127#page=9).

For any complex u of modulus one the following pairs have unit energy.

    (1,0) → (r,r) → (0,1) → (ur,r) → (u,0)

Every adjacent overlap is r, including the last because conjugate(u) times u equals one. The first and final records agree. The Lean theorem `forced` shows that every lift of these records satisfying this rule from (1,0) ends at (u,0). The proof uses `uniqueStep` to force the representative at each step. It requires no clock.

The fourth record carries the distinction between paths. Replacing (ur,r) with (ur,ur) gives the same record as (r,r), so the return retraces the outward route. The theorem `retrace` forces the original endpoint for every choice of that label.

Thus endpoints and even the entire sequence of adjacent overlaps miss the phase that the ordered records determine. An external phase reference would be needed to compare representatives experimentally. This model assumes a transport rule and supplies no physical dynamics or irreversible memory mechanism.

Run `sh atlas/check-phase-transport.sh` to audit [the five proofs](PhaseTransport.lean).
