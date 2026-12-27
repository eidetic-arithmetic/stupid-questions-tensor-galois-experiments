"""Finite-field stress checks for Rank-Two sections 6 to 8. Independent contraction rows."""

from itertools import product
from collections import Counter


def rows(terms, y):
    a = [[0] * 8 for _ in range(8)]
    for cij, tri in terms.items():
        i, j, k = map(int, cij)
        for l, r, m in ((i, j, k), (j, k, i), (k, i, j)):
            a[l][r] += tri * y[m]
            a[l][m] -= tri * y[r]
    return a


def standard(terms, y):
    return rows(dict.fromkeys(terms.split(), 1), y)


def rank(a):
    pivots = {}
    for r in a:
        row = [v % p for v in r]
        for i, x in enumerate(row):
            if x:
                if i not in pivots:
                    pivots[i] = [v * pow(x, -1, p) % p for v in row]
                    break
                row[:] = [(u - x * v) % p for u, v in zip(row, pivots[i])]
    return len(pivots)


def zero(a, x):
    return all(sum(v * u for v, u in zip(row, x)) % p == 0 for row in a)


def space(n):
    return product(range(p), repeat=n)


def volume2():
    count = 0
    for s, w, n, m, z, b in space(6):
        if not (z or b) or not (n or m):
            continue
        a = standard("012 167 247 265 345", (s, 0, 0, w, n * z, n * b, m * z, m * b))
        # W=l z, x=(r,a,b,h,l,U_1,U_2).
        a = [r[:4] + [r[4] * z + r[5] * b] + r[6:] for r in a]
        extra = [
            [0, m, n, 0, 0, 0, 0],
            [0, s, 0, 0, 0, -n * b, n * z],
            [0, 0, s, 0, 0, m * b, -m * z],
            [0, 0, m, n, -w, 0, 0],
        ]
        assert rank(a) == rank(a + extra) == rank(extra) == 3, (s, w, n, m, z, b)
        count += 1
    return count


def volume1():
    count = 0
    for s, n, u, v, z in space(5):
        if not (s or n or z) or not (n or u or v):
            continue
        a = standard("012 167 237 345", (s, 0, 0, n, u, v, z, 0))
        assert rank(a) == 4
        assert zero(a, (1, n, -z, 0, 0, 0, 0, -s))
        assert zero(a, (1, 0, 0, n, u, v, 0, 0))
        assert zero(a, (0, 0, 0, 0, 0, 0, 1, 0)) and zero(a, (1, 0, 0, 0, 0, 0, 0, 0))
        count += 1
    return count


def symmetric():
    count = 0
    for s, n, z, b, t, u in space(6):
        a = standard(
            "012 345 136 147 246 257", (s, 0, 0, n * z * z, n * z * b, n * b * b, t, u)
        )
        good = n and (z or b)
        if not good:
            assert rank(a) == (4 if t or u else 2 if s else 0)
            continue
        assert rank(a) == 4
        # (a,b)=m Jz.
        a = [[r[0], r[1] * b - r[2] * z] + r[3:] for r in a]
        extra = [
            [0, u, n * b, -n * z, 0, 0, 0],
            [0, -t, 0, n * b, -n * z, 0, 0],
            [0, -s * z, t, u, 0, -n * z * z, -n * z * b],
            [0, -s * b, 0, t, u, -n * z * b, -n * b * b],
        ]
        assert rank(a) == rank(a + extra) == rank(extra) == 3
        count += 1
    return count


def incomplete():
    count = 0
    for s, w, z, t, n in space(5):
        a = standard("012 345 136 147 256", (s, 0, 0, z, 0, w, t, n))
        if w or z or t:
            assert rank(a) == 4
            assert zero(a, (1, w, -z, -n, t, 0, -s, 0))
            assert zero(a, (1, 0, 0, z, 0, w, t, 0))
            assert zero(a, (1, 0, 0, 0, 0, 0, 0, 0)) and zero(
                a, (0, 0, 0, 0, 0, 0, 0, 1)
            )
            count += 1
        else:
            assert rank(a) <= 4
    return count


def cyclic():
    count = Counter()
    # h1,h2,u1,u2,u3,v1,v2,v3
    for s, h, i, j, b, c in space(6):
        if (s * h - i * j) % p:
            continue
        a = standard("025 136 074 174 567", (0, h, s, b, c, 0, i, j))
        k = rank(a)
        if h or i or j:
            assert k == 4
            if h:
                assert zero(a, (h, 0, 0, 0, c, 0, 0, j))
                assert zero(a, (0, h, 0, b, c, 0, i, j))
                assert zero(a, (0, 0, 0, -j, -i, h, 0, 0))
            else:
                # Projection lines at h=0, including p2 or p3 zero.
                extra = (
                    [[1, 1, 0, 0, 0, 0, 0, 0], [b, 0, 0, 0, 0, j, 0, 0]]
                    if j
                    else [[0, 1, 0, 0, 0, 0, 0, 0], [-c, 0, 0, 0, 0, i, 0, 0]]
                )
                assert rank(a + extra) == 4
                assert rank(a + [[1, 0, 0, 0, 0, 0, 0, 0]]) == 5
        else:
            assert k == 2 * min(2, sum(bool(v) for v in [s, b, c]))
        count[k] += 1
    return dict(count)


def nonsplit():
    count = Counter()
    d = next(i for i in range(p) if i not in {j * j % p for j in range(p)})
    for s, h, i, j, b, c in space(6):
        if (s * h - d * i * i + j * j) % p:
            continue
        a = rows(
            {"012": 1, "156": d, "147": 1, "267": -1, "346": 1, "357": 1},
            (s, 0, 0, h, b, c, i, j),
        )
        k = rank(a)
        if h or b or c:
            assert k == 4
            for col in (1, 2):
                e = [0] * 8
                e[col] = 1
                assert rank(a + [e]) == (5 if h or col == 2 else 4)
        else:
            assert k == (2 if s else 0)
        count[k] += 1
    return dict(count)


for p in [3, 5]:
    for f in (volume2, volume1, symmetric, incomplete, cyclic, nonsplit):
        print("F", p, f.__name__, f(), flush=True)
