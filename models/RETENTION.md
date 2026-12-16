# Which records survive disconnection?

A [spatial pointer](COMMIT.md) can copy a direction exactly by a continuous, reversible stroke. Disconnect the signal and let small errors accumulate. Does the pointer still identify the direction?

Use a metric space of memories. At tick n the same map Fₙ acts on every message. Any next state within distance **strictly less** than rₙ of the result is allowed, with rₙ positive. A reader sees only the terminal state and the tick number. Success means recovering every message for every allowed error history. [MarkReach](MarkReach.lean) connects this definition to explicit trajectories. Once two messages can reach a common state at a common tick, they can do so at every later tick.

## A finite deadline

Suppose the space is connected and the maps preserve a common probability measure. Every open ball of radius r/2 has mass at least b > 0. Such a uniform b exists on compact spaces if every nonempty open set has positive mass. For k ≥ 2 messages to survive N updates at a fixed radius r, a necessary condition is

    k N b ≤ 1.

The probability here measures space. Errors can be chosen adversarially. The maps can vary by tick. For example, if b = 0.01, four messages cannot be guaranteed past tick 25. This upper bound does not guarantee survival up to tick 25.

For [the general bound](MarkCapacity.lean), take reference probabilities μₙ and lower bounds bₙ for balls of radius rₙ/2 under μₙ₊₁. Allow distortion dₙ satisfying μₙ(Fₙ⁻¹ A) ≤ μₙ₊₁(A) + dₙ for every measurable A. Then

    k Σ bₙ ≤ 1 + Σ dₙ,     0 ≤ n < N.

[MarkExpansion](MarkExpansion.lean) explains why. Each message has a set of possible states. As long as the expanded next set is proper, connectedness gives a centre at distance rₙ/2 from the unperturbed image. The open ball there is fresh space. All k balls must be disjoint while the record remains readable. Applying the distortion bound to the union charges dₙ only once. Under exact transport, [MarkConservative](MarkConservative.lean) also proves that when positive bₙ sum to more than one, **every** target is reachable from every starting point.

## Which distinctions can survive forever?

Now fix a bijection g and radius r. Assume chain recurrence. Every state can return to itself in a positive number of steps using arbitrarily small errors. This includes continuous bijections preserving a full-support probability. For the classical continuous compact connected case see [Richeson and Wiseman, Corollary 14](https://arxiv.org/pdf/0801.1635#page=8) on chain recurrence and chain mixing.

Label x with the set of rivals it can never meet at a common tick. [MarkRecurrence](MarkRecurrence.lean) synchronises two return loops by repeating them to a common length. Redirecting the final step shows that nearby points have the same label. [MarkFactor](MarkFactor.lean) proves that g permutes these labels. Each label class is both open and closed. On a compact space only finitely many occur.

[MarkWrite](MarkWrite.lean) gives the exact test. All messages remain readable at every horizon if and only if their initial labels are distinct. A continuous path from one common blank stays in one label class, even on a disconnected space. This precludes writing two permanent messages by such paths. [MarkTopology](MarkTopology.lean) applies the test to the spatial pointer and to the infinite torus left unread after a finite string of dial observations. Multiple winding classes alone do not protect a record.

## An invertible counterexample

Drop recurrence. On [−1,1] start at zero and write ±1/2 by moving continuously through the invertible gates x ↦ x + a(1 − |x|), with a running from zero to ±1/2. Disconnect the writer. Each tick now applies

    x ↦ sign(x) √|x|,      with inverse x ↦ x |x|.

The two bands |x| ≥ 1/4 stay separated under errors up to 1/4. For any larger radius r choose 1/4 < s < r. The envelope max(0, 1 − n(s − 1/4)) shrinks to zero. At each step one can clamp the new value to that envelope at a cost at most s. Every initial state can therefore reach zero at the same tick.

[MarkTrap](MarkTrap.lean), [MarkInterval](MarkInterval.lean) and [MarkThreshold](MarkThreshold.lean) prove the sharp threshold. The holding map is a homeomorphism. It fails chain recurrence and preserves no full-support probability. This separates mathematical invertibility from the conditions used in the deadline. No heat law follows.

## Try the finite checker

Use an array giving the image of each state, with states numbered from zero. Each edge permits a move in either direction **after** the permutation, and zero error is always allowed.

```sh
python3 -B models/mark_audit.py <<'JSON'
{"step":[2,3,0,1],"edges":[[0,1],[2,3]],"pair":[0,2]}
JSON
```

Two labels persist and swap at every tick. Change the step to `[0,2,3,1]` and only one label survives. The pair first meets at tick two along paths 0→0→0 and 2→3→0. The checker exits 0 for a protected pair or a capacity query, 1 for a meeting and 2 for invalid input.

The [checker](mark_audit.py) closes the edge identifications under the permutation and reconstructs shortest meeting paths. [Tests](test_mark_factor.py) compare it with an independent backwards search on all 1,589 permutations and undirected graphs through four states. Add `--lean` to emit a proof of a requested pair verdict. [MarkGraph](MarkGraph.lean) realises the graph with distances 0, 1 and 2 and uses r = 2. The proof certifies the pair verdict. The earliest time and the global label count are separate search outputs. [The build](check.sh) checks both example proofs and requires rejection after changing an edge in each example.
