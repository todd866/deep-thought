"""Numerically integrate the peer law directly, without the closed-form path."""
from math import pi, remainder, tau

periods = (11, 13, 17)
speeds = (0.8, 1.05, 1.15)


def start(slot):
    return [tau*(p-slot % p)+e for p,e in zip(periods, (-0.7, 0.3, 0.4))]


def messages(x):
    return [[remainder(y-z, tau) for y in x] for z in x]


def velocity(x):
    return [w+sum(row)/len(x) for w,row in zip(speeds, messages(x))]


def advance(x, h):
    def add(k, a):
        return [y+a*v for y,v in zip(x,k)]
    k1 = velocity(x)
    k2 = velocity(add(k1,h/2))
    k3 = velocity(add(k2,h/2))
    k4 = velocity(add(k3,h))
    return add([a+2*b+2*c+d for a,b,c,d in zip(k1,k2,k3,k4)],h/6)


def check():
    x, y = start(42), start(43)
    hits = [[], []]
    peak = 0
    for n in range(2500):
        for state, events in zip((x,y),hits):
            if all(abs(remainder(z,p*tau)) < pi for p,z in zip(periods,state)):
                events.append(n)
        for _ in range(12):
            peak = max(peak, max(abs(a-b) for u,v in zip(messages(x),messages(y))
                                 for a,b in zip(u,v)))
            x, y = advance(x,tau/12), advance(y,tau/12)
    print(hits, "maximum message discrepancy", peak)
    assert hits == [[42,2473],[43,2474]] and peak < 1e-8


if __name__ == "__main__":
    check()
