# The preparation cost of a reversible record

The [registration tape](REGISTRATION_TAPE.md) used one blank cell per write and one terminating blank. Which part of that cost survives a change of encoding?

Consider all binary histories of length zero through n. Silence adds no symbol. The decoder sees the final memory alone and must return the complete word, including its length. There are H = 2^(n+1) − 1 possible words.

## Exact finite bound

If B distinct initial memory states must each work for every word and the memory update for each fixed word is injective, at least BH memory states are necessary. Each word preserves all B distinctions and two different words must land in disjoint sets. The Lean theorem `lower` counts the pairs.

The bound is attained using two fixed permutations. Start at s = 0 in a register of H states. For a bit b in {0,1}, update

    s ← (2s + 1 + b) mod H.

Since H is odd, each write is reversible given b. Silence leaves s unchanged. Before overflow, the binary expansion of s+1 is a leading 1 followed by the bits in arrival order. The Lean list stores the newest bit first and folds from the right. The proofs `fits`, `distinct`, `fill`, `reversible` and `result` verify the encoding and its horizon. For B starts retain an untouched label with B possible values alongside the register. The register and label together have BH states.

For example n = 3 requires 15 states from a single start. Three zeros end at 7. The fourth zero wraps to the empty record. Each operation still has an inverse given its input bit. Reversibility alone does not prevent overflow.

## A bound independent of dimension

Suppose each fixed history acts on the memory by a transformation preserving a common probability law μ. Let A be any set of initial states from which a single measurable decoder works for all H words. The preimage of each correct decoding region contains A, so every region has probability at least μ(A). They are disjoint. Lean proves

    H μ(A) ≤ 1.

For ten writes the largest possible ready fraction is 1/2047 under this assumption, attained by a uniformly random register prepared successfully only when it starts at zero. If the same A works for every finite word, `unlimited` gives μ(A) = 0, even in an infinite-dimensional memory.

A null set can contain valid, deliberately prepared states. The invariant law need not be the actual preparation law. Stationarity averaged over random inputs is weaker than preservation by each input. The argument also requires the same ready set for every history and exact decoding without outside information. It places no energy price on preparation. A reversible larger system may move information into an environment, breaking injectivity of the memory update considered alone.

[Lean proofs](RecordCapacity.lean) · [Permutation and overflow tests](test_record_capacity.py)

Run `sh atlas/check-record-capacity.sh` and `python3 -B -m unittest atlas.test_record_capacity`.
