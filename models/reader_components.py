"""Connected components of the one-error confusability graph on all starts."""
from collections import Counter, defaultdict
from itertools import product
import json

if __package__:
    from .array_memory import _tick
else:
    from array_memory import _tick


def _traces(frames, n, policy):
    width = {"survey": 0, "fixed": 1, "aimed": 1, "pair": 2}[policy]
    prefix = [frames[k][k // 3] for k in range(3*n)]
    for flip in range(-1, 3*n + width):
        reports = prefix.copy()
        if 0 <= flip < 3*n:
            reports[flip] ^= 1
        suspect = [i for i in range(n) if sum(reports[3*i:3*i+3]) % 2]
        j = suspect[0] if suspect and policy != "fixed" else 0
        for k in range(3*n, 3*n + width):
            reports.append(frames[k][j] ^ int(k == flip))
        yield tuple(reports)


def _groups(records, size):
    # Two starts that can emit one common record must share every
    # guaranteed label. Take the transitive closure of these equalities.
    parent = list(range(size))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for candidates in records.values():
        p = find(next(iter(candidates)))
        for i in candidates:
            parent[find(i)] = p
    pieces = defaultdict(set)
    for i in range(size):
        pieces[find(i)].add(i)
    return {frozenset(group) for group in pieces.values()}


def compare(n=4):
    if type(n) is not int or n not in (1, 2, 4):
        raise ValueError("enumeration uses rings of 1, 2 or 4 sites")
    records = {key: defaultdict(set) for key in ("survey", "fixed", "aimed", "pair")}
    targets = {key: defaultdict(set) for key in records}
    for index, start in enumerate(product((0, 1), repeat=2*n)):
        current = list(start)
        frames = []
        for _ in range(3*n + 2):
            for _ in range(n):
                u, v = _tick(current, n)
                current = u + v
            frames.append(tuple(v))
        labels = {"survey": (), "fixed": frames[0][0], "aimed": frames[0], "pair": start}
        for policy in records:
            targets[policy][labels[policy]].add(index)
            for trace in _traces(frames, n, policy):
                records[policy][trace].add(index)
    result = {}
    for policy, logs in records.items():
        groups = _groups(logs, 1 << (2*n))
        expected = {frozenset(group) for group in targets[policy].values()}
        if groups != expected:
            raise AssertionError(f"wrong partition for {policy}")
        result[policy] = {
            "components": len(groups),
            "size_histogram": dict(Counter(map(len, groups))),
            "max_starts_per_record": max(map(len, logs.values())),
            "record_length": len(next(iter(logs))),
        }
    return result


if __name__ == "__main__":
    print(json.dumps(compare(), sort_keys=True))
