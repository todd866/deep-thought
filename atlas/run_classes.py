"""Count complete histories modulo within-bank exchanges."""
from functools import lru_cache
from math import comb
from atlas.record_winding import CYCLE, step


def counts(k):
    if k < 1:
        raise ValueError("positive bank size required")

    @lru_cache(None)
    def visit(remaining, last):
        if not any(remaining):
            return {0:1}
        u = sum(((k-n)%2)<<i for i,n in enumerate(remaining))
        result = {}
        for i,n in enumerate(remaining):
            v = u^(1<<i)
            if last == i or v not in CYCLE:
                continue
            for size in range(1,n+1):
                rest = list(remaining)
                rest[i] -= size
                delta = step(u,v) if size%2 else 0
                for d,total in visit(tuple(rest),i).items():
                    result[d+delta] = result.get(d+delta,0)+comb(n,size)*total
        return result
    return dict(sorted(visit((k,k,k),-1).items()))


if __name__ == "__main__":
    for k in range(1,11):
        dist = counts(k)
        n = sum(dist.values())
        print(k,n,(n-1).bit_length(),dist if k<=5 else "")


def append(prefix,bank,bit):
    if prefix and prefix[-1][0] == bank:
        return prefix[:-1]+((bank,prefix[-1][1] | (1<<bit)),)
    return prefix+((bank,1<<bit),)


def compile_reader(k):
    """Explicit small-k witness. Each permutation is sparse with identity elsewhere."""
    from atlas.record_winding import vertex
    full = (1<<(3*k))-1
    out = {full:[]}
    for x in range(full-1,-1,-1):
        if vertex(x,k) not in CYCLE:
            continue
        moves = [i for i in range(3*k) if not x>>i&1 and x|(1<<i) in out]
        if moves:
            out[x] = moves
    codes = {0:{():0}}
    entries, maps = {}, {}
    for x in sorted(out):
        if x not in codes:
            continue
        for bit in out[x]:
            b = bit//k
            cube = (b,x & ~(((1<<k)-1)<<(b*k)))
            names = entries.setdefault(cube,{})
            y = x|(1<<bit)
            dest = codes.setdefault(y,{})
            for prefix,idx in codes[x].items():
                entry = prefix[:-1] if prefix and prefix[-1][0]==b else prefix
                tag = names.setdefault(entry,len(names))
                nxt = append(prefix,b,bit)
                new_idx = dest.setdefault(nxt,len(dest))
                for node,key in [(x,idx),(y,new_idx)]:
                    m = maps.setdefault((node,b),{})
                    assert m.setdefault(key,tag)==tag
    size = len(codes[full])
    for p in maps.values():
        keys,values = set(p),set(p.values())
        assert len(keys)==len(values) and max(keys|values)<size
        p.update(zip(sorted(values-keys),sorted(keys-values)))
    inv = {key:{v:u for u,v in p.items()} for key,p in maps.items()}

    def move(x,bit,state):
        y = x^(1<<bit)
        b = bit//k
        tag = maps.get((x,b),{}).get(state,state)
        return inv.get((y,b),{}).get(tag,tag)
    return codes[full],move
