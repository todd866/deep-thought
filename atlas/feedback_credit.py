"""Finite reversible state machines with exact feedback-credit accounting.

States are numbered ``0 .. m-1``.  A permutation is represented by its
destination tuple: ``perm[i]`` is the state reached from ``i``.  Distributions
are tuples of :class:`fractions.Fraction`, so all midpoint and score identities
remain exact.
"""

from fractions import Fraction
from itertools import combinations


def _as_distribution(values, size=None):
    values = tuple(Fraction(value) for value in values)
    if size is not None and len(values) != size:
        raise ValueError("distribution has the wrong number of states")
    if any(value < 0 for value in values) or sum(values) != 1:
        raise ValueError("distribution must be nonnegative and sum to one")
    return values


def push(distribution, permutation):
    """Push a state law forward through a destination-tuple permutation."""
    distribution = tuple(Fraction(value) for value in distribution)
    permutation = tuple(permutation)
    n = len(distribution)
    if sorted(permutation) != list(range(n)):
        raise ValueError("not a permutation of the state set")
    result = [Fraction(0) for _ in range(n)]
    for source, mass in enumerate(distribution):
        result[permutation[source]] += mass
    return tuple(result)


def midpoint(left, right):
    """Return the unbiased midpoint of two distributions."""
    if len(left) != len(right):
        raise ValueError("distributions have different sizes")
    return tuple((Fraction(a) + Fraction(b)) / 2 for a, b in zip(left, right))


def gini(distribution):
    """The unordered-pair Gini potential ``sum_{i<j} |p_i-p_j|``."""
    p = tuple(Fraction(value) for value in distribution)
    return sum((abs(p[i] - p[j]) for i, j in combinations(range(len(p)), 2)), Fraction(0))


def total_variation(left, right):
    """Total variation distance, exactly ``1/2 * ||left-right||_1``."""
    if len(left) != len(right):
        raise ValueError("distributions have different sizes")
    return sum((abs(Fraction(a) - Fraction(b)) for a, b in zip(left, right)), Fraction(0)) / 2


class StateMachine:
    """A binary reversible machine with state labels in ``{0, 1}``."""

    def __init__(self, permutation0, permutation1, labels):
        self.permutations = (tuple(permutation0), tuple(permutation1))
        self.labels = tuple(labels)
        n = len(self.labels)
        if n == 0 or any(label not in (0, 1) for label in self.labels):
            raise ValueError("labels must be a nonempty binary tuple")
        for permutation in self.permutations:
            if sorted(permutation) != list(range(n)):
                raise ValueError("each transition must be a permutation")

    @property
    def size(self):
        return len(self.labels)

    def transition(self, state, bit):
        """Apply ``P_bit`` and return ``(new_state, +/-1 credit)``."""
        if state not in range(self.size) or bit not in (0, 1):
            raise ValueError("state or input bit out of range")
        new_state = self.permutations[bit][state]
        return new_state, 1 if self.labels[new_state] == bit else -1

    def evolve(self, distribution, weights=(Fraction(1, 2), Fraction(1, 2))):
        """Push a law through both transitions and mix with ``weights``.

        The default is the unbiased midpoint.  Nonuniform weights are useful
        for checking the transition independently of the fair-bit theorem.
        """
        p = _as_distribution(distribution, self.size)
        w0, w1 = _as_distribution(weights, 2)
        return tuple(w0 * a + w1 * b for a, b in zip(
            push(p, self.permutations[0]), push(p, self.permutations[1])))

    def expected_credit(self, distribution, weights=(Fraction(1, 2), Fraction(1, 2))):
        """Expected one-step credit after applying a random input bit."""
        p = _as_distribution(distribution, self.size)
        w0, w1 = _as_distribution(weights, 2)
        return sum((p[state] * w * self.transition(state, bit)[1]
                    for bit, w in enumerate((w0, w1)) for state in range(self.size)), Fraction(0))

    def fair_step(self, distribution):
        """Return ``(next law, expected credit, TV, G-drop)`` for fair bits."""
        p = _as_distribution(distribution, self.size)
        p0, p1 = push(p, self.permutations[0]), push(p, self.permutations[1])
        nxt = midpoint(p0, p1)
        return nxt, self.expected_credit(p), total_variation(p0, p1), gini(p) - gini(nxt)

    def run(self, distribution, steps, weights=(Fraction(1, 2), Fraction(1, 2))):
        """Run ``steps`` distributional updates, returning law and total credit."""
        if steps < 0:
            raise ValueError("steps must be nonnegative")
        p = _as_distribution(distribution, self.size)
        total = Fraction(0)
        for _ in range(steps):
            total += self.expected_credit(p, weights)
            p = self.evolve(p, weights)
        return p, total


def sharp_family(size):
    """Construct the ``m``-state alternating-swap family from the note."""
    if size < 1:
        raise ValueError("size must be positive")
    p0, p1 = list(range(size)), list(range(size))
    for i in range(0, size - 1, 2):
        p0[i], p0[i + 1] = p0[i + 1], p0[i]
    for i in range(1, size - 1, 2):
        p1[i], p1[i + 1] = p1[i + 1], p1[i]
    return StateMachine(p0, p1, tuple(i % 2 == 0 for i in range(size)))
