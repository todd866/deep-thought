"""Check permanent distinguishability under a permutation and local errors.

Read JSON on stdin. 'step' is a permutation of 0,...,n-1. Each undirected
edge in 'edges' allows an error after the exact step. Staying put after the
step is always allowed. An optional 'pair' asks for the first common state.
"""
import argparse
from collections import deque
import json
import sys


def _labels(step, edges):
    """Close edge identifications under the update, propagating each merge."""
    n = len(step)
    parent = list(range(n))
    size = [1]*n

    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    pending = deque(edges)
    while pending:
        i, j = pending.popleft()
        x, y = root(i), root(j)
        if x == y:
            continue
        if size[x] < size[y]:
            x, y = y, x
        parent[y] = x
        size[x] += size[y]
        # A spanning forest suffices. Images of redundant edges follow
        # by transitivity once the images of forest edges agree.
        pending.append((step[i], step[j]))
    numbers = {}
    return [numbers.setdefault(root(x), len(numbers)) for x in range(n)]


def _first_collision(step, edges, pair):
    """Synchronous forward search with predecessor histories for both marks."""
    n = len(step)
    near = [{x} for x in range(n)]
    for x, y in edges:
        near[x].add(y)
        near[y].add(x)
    near = [sorted(row) for row in near]
    histories = [[{x: None}] for x in pair]
    # Independent choices make the product of these two layers exactly
    # the reachable pairs. Along a shortest witness, if an unordered
    # pair recurs, splice out the loop (swap the two tails if needed).
    # Thus at most n choose 2 off-diagonal pairs precede the meeting.
    for tick in range(n*(n-1)//2 + 1):
        common = histories[0][-1].keys() & histories[1][-1].keys()
        if common:
            paths = []
            for history in histories:
                path = [min(common)]
                for layer in history[:0:-1]:
                    path.append(layer[path[-1]])
                paths.append(path[::-1])
            return {"tick": tick, "paths": paths}
        for history in histories:
            layer = {}
            for x in history[-1]:
                for y in near[step[x]]:
                    layer.setdefault(y, x)
            history.append(layer)
    raise AssertionError("partition predicted a meeting without a synchronous witness")


def audit(data):
    if not isinstance(data, dict) or not {"step", "edges"} <= data.keys() <= {"step", "edges", "pair"}:
        raise ValueError("expected step, edges and an optional pair")
    step, edges = data["step"], data["edges"]
    if (not isinstance(step, list) or not step or any(type(x) is not int for x in step)
            or sorted(step) != list(range(len(step)))):
        raise ValueError("step must be a nonempty permutation starting at zero")

    def valid(pair):
        return (isinstance(pair, list) and len(pair) == 2
                and all(type(x) is int and 0 <= x < len(step) for x in pair))

    if not isinstance(edges, list) or not all(map(valid, edges)):
        raise ValueError("each edge must contain two valid indices")
    if "pair" in data and not valid(data["pair"]):
        raise ValueError("pair must contain two valid indices")

    labels = _labels(step, edges)
    count = max(labels) + 1
    rotation = [None]*count
    for x, label in enumerate(labels):
        next_label = labels[step[x]]
        if rotation[label] not in (None, next_label):
            raise AssertionError("update splits a label")
        rotation[label] = next_label
    if len(set(rotation)) != count:
        raise AssertionError("label update is not a permutation")
    result = {"capacity": count, "labels": labels, "label_step": rotation}
    if "pair" in data:
        x, y = data["pair"]
        result["status"] = "protected" if labels[x] != labels[y] else "confusable"
        if labels[x] == labels[y]:
            result.update(_first_collision(step, edges, (x, y)))
    return result


def certificate(data, result):
    """Emit only validated integers and fixed Lean syntax. Check with Lean."""
    if "pair" not in data:
        raise ValueError("--lean requires a pair")
    step = data["step"]
    x, y = data["pair"]

    def table(values, size):
        return f"fun i => ({values} : List (Fin {size})).getD i 0"

    def permutation(name, values):
        size = len(values)
        inv = [0]*size
        for i, j in enumerate(values):
            inv[j] = i
        return [
            f"def {name} : Equiv.Perm (Fin {size}) where",
            f"  toFun := {table(values, size)}",
            f"  invFun := {table(inv, size)}",
            "  left_inv := by unfold Function.LeftInverse; decide",
            "  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide",
        ]

    n = len(step)
    edges = ", ".join(f"({a},{b})" for a, b in data["edges"])
    lines = ["import MarkGraph", "open DeepThought.MarkGraph", "namespace DeepThought.MarkExample",
             f"def edge (i j : Fin {n}) : Bool :=",
             f"  decide ((i.val,j.val) ∈ ([{edges}] : List (ℕ × ℕ)))",
             *permutation("step", step)]
    if result["status"] == "protected":
        lines.extend([*permutation("rotation", result["label_step"]),
                      f"def label : Fin {n} → Fin {result['capacity']} := "
                      f"{table(result['labels'], result['capacity'])}",
                      f"theorem verdict : Permanent edge step {x} {y} :=",
                      f"  protect edge step label rotation {x} {y} (by decide) (by decide) (by decide)"])
    else:
        a, b = result["paths"]
        lines.extend([f"def first : ℕ → Fin {n} := {table(a, n)}",
                      f"def second : ℕ → Fin {n} := {table(b, n)}",
                      f"theorem verdict : ¬ Permanent edge step {x} {y} :=",
                      f"  meet edge step {x} {y} {result['tick']} first second "
                      "(by decide) (by decide) (by decide)"])
    return "\n".join(lines + ["#print axioms verdict", "end DeepThought.MarkExample"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="export a Lean proof of the pair verdict")
    args = parser.parse_args()
    try:
        data = json.load(sys.stdin)
        result = audit(data)
        if args.lean:
            print(certificate(data, result))
            return 0
    except (ValueError, OSError) as exc:
        print(f"invalid memory — {exc}", file=sys.stderr)
        return 2
    json.dump(result, sys.stdout, indent=2)
    print()
    return int(result.get("status") == "confusable")


if __name__ == "__main__":
    raise SystemExit(main())
