"""One movable reader on a binary ring, with corruption after sampling.

Report k (zero-based) reads just one second cell at physical tick (k+1)*n.
The policy receives only the reported bit and knows the clock and ring size.
"""
import json
from itertools import product
import sys

if __package__:
    from .array_memory import _tick
else:
    from array_memory import _tick


def budget(n, strategy):
    if type(n) is not int or n not in (1, 2, 4, 8, 16, 32):
        raise ValueError("n must be a power of two in 1..32")
    if strategy == "two":
        return 2*n
    if strategy == "five":
        return 5*n
    if strategy in ("three_plus_two", "forward"):
        return 3*n + 2
    raise ValueError("use two, five, three_plus_two or forward")


def _initial(letters):
    # Invert ReaderClock.letters and then the successive ArrayClock shears.
    n = len(letters)
    u = [b for a, b in letters]
    v = [a ^ b for a, b in letters]
    step = n // 2
    while step:
        u = [u[i] ^ v[(i + step) % n] for i in range(n)]
        step //= 2
    return u + v


def _local(bits, start):
    # A full five-symbol block corrects one flip. Two symbols have no redundancy.
    for a, b in product((0, 1), repeat=2):
        cycle = (a, b, a ^ b)
        wrong = sum(bit != cycle[(start+k) % 3] for k, bit in enumerate(bits))
        if wrong <= (len(bits) == 5):
            return a, b
    return None


def decode(n, strategy, read):
    """Request one bit at a time. Return an estimate without access to the truth."""
    budget(n, strategy)
    letters = []
    if strategy in ("two", "five"):
        size = 2 if strategy == "two" else 5
        for j in range(n):
            letters.append(_local([read(j) for _ in range(size)], size*j))
    else:
        flagged = None
        for j in range(n):
            a, b, c = read(j), read(j), read(j)
            if strategy == "forward" and flagged is not None:
                # Spending two extra readings shifts all later blocks by two.
                letters.append((b, c))
            elif a ^ b ^ c:
                flagged = j
                if strategy == "forward":
                    letters.append((read(j), read(j)))
                else:
                    letters.append(None)
            else:
                letters.append((a, b))
        if flagged is None:
            # Pad both schedules to a uniform worst-case length.
            end = n - 1 if strategy == "forward" else 0
            read(end)
            read(end)
        elif strategy == "three_plus_two":
            letters[flagged] = (read(flagged), read(flagged))
    return None if None in letters else _initial(letters)


def audit(data):
    if not isinstance(data, dict) or set(data) != {"n", "state", "strategy", "errors"}:
        raise ValueError("expected n, state, strategy and errors")
    n, state, strategy, errors = (data[k] for k in ("n", "state", "strategy", "errors"))
    size = budget(n, strategy)
    if (not isinstance(state, list) or len(state) != 2*n or
            any(type(bit) is not int or bit not in (0, 1) for bit in state)):
        raise ValueError("state must list n first bits followed by n second bits")
    if (not isinstance(errors, list) or
            any(type(index) is not int or not 0 <= index < size for index in errors) or
            len(set(errors)) != len(errors)):
        raise ValueError("errors must be distinct zero-based report indices within budget")
    flips = set(errors)
    current = list(state)
    route, values = [], []

    def read(site):
        nonlocal current
        for _ in range(n):
            u, v = _tick(current, n)
            current = u + v
        reply = current[n + site] ^ int(len(route) in flips)
        route.append(site)
        values.append(reply)
        return reply

    estimate = decode(n, strategy, read)
    assert len(route) == size
    return {
        "strategy": strategy, "n": n, "budget": size, "last_tick": size*n,
        "sites": route, "reports": values, "estimate": estimate,
        "exact": estimate == state,
        "within_guarantee": len(errors) <= (0 if strategy == "two" else 1),
    }


def main():
    try:
        result = audit(json.load(sys.stdin))
    except ValueError as exc:
        print(json.dumps({"status": "malformed", "reason": str(exc)}))
        return 2
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
