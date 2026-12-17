"""Binary winding pairings on a periodic layer. Rows are bit masks."""
from fractions import Fraction as F


def slips(phases):
    """Carry on each positively oriented edge, in turns, modulo two."""
    return tuple((b-a+F(1,2))//1 % 2 for a,b in zip(phases,phases[1:]+phases[:1]))


def pair(rows, x, y):
    return sum(((x>>i)&1)*(row & y).bit_count()
               for i,row in enumerate(rows)) % 2


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            key = row.bit_length()
            if key not in pivots:
                pivots[key] = row
                break
            row ^= pivots[key]
    return len(pivots)


def negative(rows):
    """Probability with independent uniform horizontal and vertical vectors."""
    return (1-F(1,2**rank(rows)))/2


def move_to_column(layer):
    """Record adjacent pair toggles reducing a repeated layer to (0,0)."""
    active = set(layer)
    moves = []
    for i,j in sorted(layer, reverse=True):
        if (i,j) not in active or (i,j) == (0,0):
            continue
        while i or j:
            dest = (i-1,j) if i else (0,j-1)
            moves.append(((i,j),dest))
            active.symmetric_difference_update(((i,j),dest))
            i,j = dest
    return active,moves


if __name__ == "__main__":
    for pairs in range(1,7):
        matrix = [1 << (i^1) for i in range(2*pairs)]
        print(pairs, negative(matrix))


def cup(a,b):
    """Cubical cup on an L by L torus, with x,y outgoing bits per vertex."""
    n = len(a)
    return tuple(tuple((a[i][j][0] & b[(i+1)%n][j][1]) ^
                       (a[i][j][1] & b[i][(j+1)%n][0])
                       for j in range(n)) for i in range(n))
