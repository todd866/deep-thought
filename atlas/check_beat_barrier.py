"""Exhaust the sublevel connectivity of the single-flip state graph."""
from collections import deque


def barrier(rows, cols):
    n = rows*cols
    edges = [(i,i+1) for i in range(n) if i%cols != cols-1]
    edges += [(i,i+cols) for i in range(n-cols)]
    costs = [sum(((x>>i)^(x>>j))&1 for i,j in edges) for x in range(1<<n)]
    for budget in range(len(edges)+1):
        seen = {0}
        queue = deque([0])
        while queue:
            x = queue.popleft()
            for i in range(n):
                y = x ^ (1<<i)
                if costs[y] <= budget and y not in seen:
                    seen.add(y)
                    queue.append(y)
        if (1<<n)-1 in seen:
            return budget


if __name__ == "__main__":
    for side in range(2,5):
        line = barrier(1,side**2)
        sheet = barrier(side,side)
        assert line == 1 and sheet == (2 if side==2 else side+1)
        print(side**2, "copies, line",line,"sheet",sheet)
