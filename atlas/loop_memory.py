"""Reversible edge labels that distinguish all positive winding schedules."""
from math import factorial


def ranks(k):
    if k < 1:
        raise ValueError("positive bank size required")
    q = 2**(k-1)
    return 1+6*q*q*(q-1), factorial(k)**3


def potential(bank, other, perm):
    """Swap specified prefix extensions with their inputs, fixing other states."""
    j = other.bit_count()
    if bank.bit_count() != j+1:
        return perm
    prefix = perm[:j]
    missing = bank & ~sum(1<<x for x in prefix)
    if missing.bit_count() != 1:
        return perm
    value = missing.bit_length()-1
    tail = sorted(perm[j:])
    base = prefix+tuple(tail)
    tail.remove(value)
    target = prefix+(value,)+tuple(tail)
    return target if perm == base else base if perm == target else perm


def update(x, bit, reg):
    """A, B, C use the count in B, C, A respectively (A leads C by one)."""
    k = len(reg[0])
    b = bit//k
    mask = (1<<k)-1
    here = (x>>(k*b)) & mask
    other = (x>>(k*((b+1)%3))) & mask
    if b == 2:
        if not other:
            return reg
        other &= other-1
    nxt = here^(1<<(bit%k))
    out = potential(nxt,other,potential(here,other,reg[b]))
    return reg[:b]+(out,)+reg[b+1:]


def positive(program):
    k = len(program[0])
    x = 0
    reg = (tuple(range(k)),)*3
    for level in range(k):
        for b in range(3):
            bit = b*k+program[b][level]
            reg = update(x,bit,reg)
            x ^= 1<<bit
    return x,reg
