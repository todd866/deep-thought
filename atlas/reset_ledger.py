"""Shannon bits for deterministic comparison with local side information."""
from collections import defaultdict
from math import fsum, log2
from atlas.merge_read import schedule


def entropy(masses):
    return -fsum(x*log2(x) for x in masses if x>0)


def independent(n,e,width,p=.5):
    """State distribution propagated across independent Bernoulli inputs."""
    if not 0 <= p <= 1:
        raise ValueError("invalid mismatch probability")
    dist = {0:1.}
    losses,information = [],[]
    for lo,hi,merge in schedule(n,e,width):
        nxt = defaultdict(float)
        conditional = 0.
        for b,prob in enumerate((1-p,p)):
            branch = defaultdict(float)
            for s,mass in dist.items():
                dest = min(hi,max(lo,s+b))
                branch[dest] += mass
                nxt[dest] += mass*prob
            conditional += prob*entropy(branch.values())
        losses.append(entropy(dist.values())-conditional if merge else 0.)
        information.append(entropy(nxt.values())-conditional)
        dist = nxt
    return fsum(losses),entropy(dist.values()),fsum(information)


def joint(words,update):
    """Weighted finite input law. Compute local losses from joint tables."""
    n = len(next(iter(words)))
    states = {w:0 for w in words}
    total = 0.
    for i in range(n):
        triples,pairs = defaultdict(float),defaultdict(float)
        for w,prob in words.items():
            x,s = w[i],states[w]
            dest = update(i,s,x)
            triples[s,dest,x] += prob
            pairs[dest,x] += prob
            states[w] = dest
        total += entropy(triples.values())-entropy(pairs.values())
    final = defaultdict(float)
    for w,prob in words.items():
        final[states[w]] += prob
    return total,entropy(final.values())
