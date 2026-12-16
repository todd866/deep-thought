"""Exact GF(2) audit of a burst-written array ring."""
import json
from math import gcd
import sys

MAX_N = 48
MAX_QUIET = 100_000


def _check(data):
    if (not isinstance(data, dict) or not {"n", "quiet", "site"} <= set(data)
            or not set(data) <= {"n", "quiet", "site", "stride"}):
        raise ValueError("expected n, quiet, site and optional stride")
    n, quiet, site = data["n"], data["quiet"], data["site"]
    if any(isinstance(x, bool) or not isinstance(x, int) for x in (n, quiet, site)):
        raise ValueError("n, quiet and site must be integers")
    if not 1 <= n <= MAX_N or not 0 <= quiet <= MAX_QUIET or not 0 <= site < n:
        raise ValueError("out of range")
    stride = data.get("stride", 1)
    if type(stride) is not int or not 1 <= stride <= 64:
        raise ValueError("stride must be an integer in 1..64")
    return n, quiet, site, stride


def _tick(state, n):
    u, v = state[:n], state[n:]
    return v[:], [u[(j - 1) % n] ^ v[(j - 1) % n] for j in range(n)]


def _apply(columns, vector):
    result = 0
    bit = 0
    while vector:
        if vector & 1:
            result ^= columns[bit]
        vector >>= 1
        bit += 1
    return result


def _transition_columns(n):
    columns = []
    for bit in range(2 * n):
        state = [0] * (2 * n)
        state[bit] = 1
        u, v = _tick(state, n)
        columns.append(sum(value << j for j, value in enumerate(u + v)))
    return columns


def _advance(columns, vectors, exponent):
    while exponent:
        if exponent & 1:
            vectors = [_apply(columns, v) for v in vectors]
        exponent >>= 1
        if exponent:
            columns = [_apply(columns, c) for c in columns]
    return vectors


def _rank_profile(vectors):
    pivots = {}
    ranks = [0]
    for vector in vectors:
        while vector:
            bit = vector.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = vector
                break
            vector ^= pivots[bit]
        ranks.append(len(pivots))
    return ranks


def _nullspace(rows, width):
    rows = [row for row in rows if row]
    pivots = []
    rank = 0
    for bit in range(width):
        pivot = next((j for j in range(rank, len(rows)) if rows[j] >> bit & 1), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for j in range(len(rows)):
            if j != rank and (rows[j] >> bit & 1):
                rows[j] ^= rows[rank]
        pivots.append(bit)
        rank += 1
    free = [bit for bit in range(width) if bit not in pivots]
    basis = []
    for bit in free:
        vector = 1 << bit
        for row, pivot in zip(rows, pivots):
            if row >> bit & 1:
                vector |= 1 << pivot
        basis.append(vector)
    return basis


def _state_columns(n, quiet):
    burst = [1 << (n + (bit + 1) % n) for bit in range(n)]
    return _advance(_transition_columns(n), burst, quiet)


def _output_rows(columns, n, site):
    rows = []
    for coordinate in range(2 * n):
        if coordinate in (site, n + site):
            continue
        row = 0
        for bit, column in enumerate(columns):
            row |= ((column >> coordinate) & 1) << bit
        rows.append(row)
    return rows


def _bits(mask, n):
    return [(mask >> i) & 1 for i in range(n)]


def _span_ranks(n, site):
    # A flip of v_site after each tick gives T^r e_v, r=0,...,h-1.
    state = [0] * (2 * n)
    state[n + site] = 1
    vectors = []
    for _ in range(2 * n):
        vectors.append(sum(bit << i for i, bit in enumerate(state)))
        u, v = _tick(state, n)
        state = u + v
    return _rank_profile(vectors)


def _compare(n, site, stride):
    """Compare one fixed site, a simultaneous panel and a single moving reader."""
    count = gcd(n, stride)
    sites = [(site + offset) % n for offset in range(count)]
    # Each entry tracks one cell as a linear form in the initial 2n bits.
    state = [1 << bit for bit in range(2 * n)]
    solo, panel, mobile = [], [], []
    length = 2 * n // count
    for frame in range(2 * n):
        for _ in range(stride):
            u, v = _tick(state, n)
            state = u + v
        solo.append(state[n + site])
        mobile.append(state[n + sites[frame // length]])
        if frame < length:
            panel.extend(state[n + j] for j in sites)
    kernel = _nullspace(solo, 2 * n)
    return {
        "stride": stride,
        "readout_ranks": _rank_profile(solo),
        "readout_full": not kernel,
        "readout_mate_of_zero": _bits(kernel[0], 2 * n) if kernel else None,
        "panel_sites": sites,
        "panel_frames": length,
        "panel_rank": _rank_profile(panel)[-1],
        "mobile_ranks": _rank_profile(mobile),
    }


def audit(data):
    n, quiet, site, stride = _check(data)
    columns = _state_columns(n, quiet)
    kernel = _nullspace(_output_rows(columns, n, site), n)
    basis = [_bits(mask, n) for mask in kernel]
    own = all(not vector[site] for vector in basis)
    ranks = _span_ranks(n, site)
    collision = None
    if basis:
        candidate = next((vector for vector in basis if vector[site]), basis[0])
        collision = {"base": [0] * n, "other": candidate}
    return {
        "status": "ok", "n": n, "quiet": quiet, "site": site,
        **_compare(n, site, stride),
        "silent_basis": basis, "silent_dimension": len(basis),
        "own_bit_recoverable": own,
        "whole_vector_recoverable": not basis,
        "collision": collision,
        "flip_span_ranks": ranks,
        "flip_span_full": ranks[-1] == 2 * n,
    }


def main():
    try:
        result = audit(json.load(sys.stdin))
    except (ValueError, json.JSONDecodeError) as exc:
        result, code = {"status": "malformed", "reason": str(exc)}, 2
    else:
        code = 0
    json.dump(result, sys.stdout, sort_keys=True)
    print()
    return code


if __name__ == "__main__":
    raise SystemExit(main())
