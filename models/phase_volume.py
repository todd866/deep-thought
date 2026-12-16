"""Exact uniform-start volume for nine-label phase obstructions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial

if __package__:
    from .phase_phrase import extend
else:
    from phase_phrase import extend


def removable(tail):
    forbidden = (0,)*4 + tail
    masks = [{i for i, (a, b) in enumerate(zip(extend(seed, 9), forbidden)) if a == b}
             for seed in product(range(3), repeat=4)]
    return None if not all(masks) else frozenset(i for i in range(9) if {i} in masks)


def obstruction_tails():
    """Classify normalized forbidden tails by the ability to omit each label."""
    for tail in product(range(3), repeat=5):
        options = removable(tail)
        if options is not None:
            yield tail, len(options) == 9


def carries(tail):
    residues = [(v-sum(tail[max(0, i-4):i])) % 3 for i, v in enumerate(tail)]
    return product(*[(0, 3) if r == 0 else (r,) for r in residues])


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * a * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def forms(digits):
    rows = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    offsets = [0]*4
    for d in digits:
        rows.append(tuple(map(sum, zip(*rows[-4:]))))
        offsets.append(sum(offsets[-4:])+d)
    return rows, offsets


@lru_cache(None)
def bases(length):
    rows, _ = forms((0,)*length)
    result = []
    for idx in combinations(range(len(rows)), 4):
        mat = [rows[i] for i in idx]
        det = determinant(mat)
        if not det:
            continue
        adj = [[(-1)**(i+j)*determinant([r[:j]+r[j+1:] for r in mat[:i]+mat[i+1:]])
                for i in range(4)] for j in range(4)]
        if det < 0:
            adj = [[-a for a in row] for row in adj]
        result.append((idx, abs(det), adj))
    return result


def vertices(digits):
    """Return each rational vertex with its tight slab boundaries."""
    rows, offsets = forms(digits)
    result = {}
    for idx, det, adj in bases(len(digits)):
        for rhs in product(*[(offsets[i], offsets[i]+1) for i in idx]):
            a, b, c, d = rhs
            nums = [p*a+q*b+r*c+s*d for p, q, r, s in adj]
            if min(nums) < 0 or max(nums) > det:
                continue
            u, v, w, z = nums
            for p, q, r, s in rows[4:]:
                i = len(nums)
                value = p*u+q*v+r*w+s*z-offsets[i]*det
                if not 0 <= value <= det:
                    break
                nums.append(value)
            else:
                point = tuple(F(n, det) for n in nums[:4])
                result[point] = {(i, x == det) for i, x in enumerate(nums) if x in (0, det)}
    return result


def simplices(points, walls, dim):
    """Cone the facets opposite one vertex. Lower dimensional pieces contribute zero."""
    if len(points) < dim+1:
        return
    apex = min(points)
    if dim == 0:
        yield (apex,)
        return
    cuts = {points & wall for wall in walls if apex not in wall}
    for face in cuts:
        if len(face) >= dim and not any(face < other for other in cuts):
            for base in simplices(face, walls, dim-1):
                yield (apex,)+base


def volume(digits):
    data = vertices(digits)
    walls = {}
    for x, active in data.items():
        for key in active:
            walls.setdefault(key, set()).add(x)
    total = F(0)
    for a, *base in simplices(frozenset(data), list(map(frozenset, walls.values())), 4):
        total += abs(determinant([tuple(x-y for x, y in zip(v, a)) for v in base]))
    return total/factorial(4)


def census():
    for tail, minimal in obstruction_tails():
        for digits in carries(tail):
            mass = volume(digits)
            if mass:
                yield tail, minimal, digits, mass


if __name__ == "__main__":
    cases = list(census())
    for case in cases:
        print(*case)
    print("no plan", sum(c[-1] for c in cases))
    print("sphere", sum(c[-1] for c in cases if c[1]))
