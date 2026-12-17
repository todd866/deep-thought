"""Exact finite diagnostics for the dyadic winding recurrence."""

def pulse(i):
    return int(i>0 and i&(i-1)==0)


def prefix(b,n,terminal=0,degree=1):
    if n<0 or degree<1:
        raise ValueError("expected nonnegative horizon and positive degree")
    values=[terminal]
    for i in reversed(range(n)):
        values.append(degree*b(i)+2*values[-1])
    return values[::-1]


def least_initial(b,n,degree=1):
    residue=prefix(b,n,degree=degree)[0]%(1<<n)
    return min(residue,(1<<n)-residue)


def modular(b,n,m):
    """First n+1 terms of a global solution, with access to future bits."""
    if m<1 or n<0:
        raise ValueError("positive modulus and nonnegative horizon required")
    dyadic=m & -m
    odd=m//dyadic
    depth=dyadic.bit_length()-1
    future=prefix(b,n+depth)
    a=0
    result=[]
    for i in range(n+1):
        y=future[i]%dyadic
        result.append(y+dyadic*((a-y)*pow(dyadic,-1,odd)%odd))
        a=(a-b(i))*pow(2,-1,odd)%odd
    return result


if __name__=="__main__":
    for n in (4,8,16,32,64,128):
        print(n,least_initial(pulse,n))
