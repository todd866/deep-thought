"""Compare windings 0 and F_k at y = (sqrt(5) - 1)/2 from phase 1.

At positive integer times the zero winding always reads true. The other
reads false when its real part is negative. All calculations are exact.
"""
from math import isqrt


def first_flip(k: int) -> tuple[int, int]:
    """Return (F_k, first time the two bits differ), with F_1 = F_2 = 1."""
    if k < 1:
        raise ValueError("expected a positive Fibonacci index")
    m, nxt = 0, 1
    for _ in range(k):
        m, nxt = nxt, m + nxt

    # y² = 1-y gives F_k y - F_{k-1} = (-1)^(k-1) y^k by induction.
    # Crossing 1/4 turn first occurs at floor(y^(-k)/4) + 1.
    # This lands below 3/4 since y^k < 1/2 for k >= 2, and y < 3/4 for k = 1.
    # Expanding (1+y)^k gives y^(-k) = (2 F_{k+1} - F_k + F_k sqrt(5))/2.
    return m, (2 * nxt - m + isqrt(5 * m * m)) // 8 + 1


if __name__ == "__main__":
    print("index\twinding\tfirst false bit")
    for index in (1, 5, 10, 20, 50, 200):
        winding, time = first_flip(index)
        print(f"{index}\t{winding}\t{time}")
