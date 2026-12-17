"""Fixed-layout records of dyadic density averages in recursive child order.

Default uses the positive-floor code. Both ends must pass the same integer
lip to select the no-floor code. Use critical=True instead at L=2 with
uniform coordinate marginals, or critical="torus" for periodic L=4.
Local checks cannot certify regularity.
"""
from fractions import Fraction as Q
from math import isqrt


def _layout(d, depth, lip, critical):
    if critical not in (False, True, "torus"):
        raise ValueError("unknown geometry")
    if critical == "torus" and (d < 2 or 2**depth < 4*d):
        raise ValueError("torus requires d>=2 and side <= 1/(4d)")
    if critical and lip is not None:
        raise ValueError('choose one code')
    if d < 1 or depth < 0:
        raise ValueError("invalid dimension or depth")
    if lip is not None and (not isinstance(lip, int) or lip < 1):
        raise ValueError("expected a positive integer Lipschitz bound")
    slope = 4 if critical == "torus" else 2 if critical else lip or 1
    return 2**d, (isqrt(d-1)+1)*slope


def _scale(b, diameter, j, r, lip):
    if lip is not None:
        unit = Q(1, 2**j * 16**r * b)
        offset = diameter * 16**r * b
        return unit, offset, (2*offset).bit_length()
    unit = Q(1, 2**j * 8**r * 16*b)
    offset = diameter * 8**r * 16*b
    return unit, offset, (2*offset).bit_length()


def encode(averages, d, depth, *, lip=None, critical=False):
    """Input is exact density averages, not cell masses. Validate local bounds only."""
    b, diameter = _layout(d, depth, lip, critical)
    layer = list(map(Q, averages))
    bounds = (Q(1,2), Q(3,2)) if lip is None else (0, 1+diameter)
    if critical:
        bounds = (0, 2)
    if len(layer) != b**depth or any(not bounds[0] <= v <= bounds[1] for v in layer):
        raise ValueError("invalid leaf data")
    chunks = []
    for r in range(1,depth+1):
        j = depth-r
        unit, offset, width = _scale(b, diameter, j, r, lip)
        parents, codes = [], []
        for i in range(0,len(layer),b):
            group = layer[i:i+b]
            parent = sum(group)/b
            parents.append(parent)
            if max(group)-min(group) > Q(diameter, 2**j):
                raise ValueError("cell oscillation exceeds bound")
            for x in group[:-1]:
                code = round((x-parent)/unit)+offset
                codes.append(format(code, f'0{width}b'))
        chunks.append(''.join(codes))
        layer = parents
    if layer != [1]:
        raise ValueError("density does not integrate to one")
    return ''.join(reversed(chunks))


def repair(raw):
    """Clip negative entries and rescale to preserve a nonnegative sibling total."""
    total = sum(raw)
    if total < 0:
        raise ValueError("negative parent mass")
    if not total:
        return [Q(0)]*len(raw)
    clipped = [max(Q(0), x) for x in raw]
    scale = Q(total)/sum(clipped)
    return [x*scale for x in clipped]


def decode(bits, d, depth, *, lip=None, critical=False):
    b, diameter = _layout(d, depth, lip, critical)
    if set(bits)-set('01'):
        raise ValueError("bad alphabet")
    layer, pos = [Q(1)], 0
    for j in range(depth):
        unit, offset, width = _scale(b, diameter, j, depth-j, lip)
        children = []
        for parent in layer:
            detail = []
            for _ in range(b-1):
                if pos+width > len(bits):
                    raise ValueError("truncated record")
                code = int(bits[pos:pos+width],2)
                if code > 2*offset:
                    raise ValueError("invalid detail")
                detail.append((code-offset)*unit)
                pos += width
            detail.append(-sum(detail))
            raw = [parent+x for x in detail]
            if lip is not None:
                raw = repair(raw)
            children.extend(raw)
        layer = children
    if pos != len(bits) or min(layer) < (Q(1,4) if lip is None and not critical else 0):
        raise ValueError("invalid reconstruction")
    return layer
