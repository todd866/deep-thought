"""Observable two-layer transcript and bounds for visible-only controllers."""
from math import expm1, log, log2


def transcript(runs,k):
    """Runs are (bank, set of labels) pairs. No within-run ordering is used."""
    words = [bank for bank,labels in runs for _ in labels]
    signs = [int(words[3*i] == 0) for i in range(k)]
    seen = [0]*3
    at = {}
    count = 0
    for bank,labels in runs:
        seen[bank] |= sum(1<<j for j in labels)
        count += len(labels)
        at[count] = tuple(seen)
    return tuple((signs[i], signs[i+1], at[3*(i+1)] if signs[i]==signs[i+1] else None)
                 for i in range(0,k-1,2))


def bounds(k):
    if k < 1:
        raise ValueError("positive number of layers required")
    n = k//2
    return -expm1(n*log(224/225)), 2*n*log2(225/224)
