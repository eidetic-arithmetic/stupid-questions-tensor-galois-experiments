"""Finite checks for Forks.tex. Keep the standard library and check_hear.py together."""
from collections import Counter
from itertools import combinations, product
from math import gcd

from check_hear import reduce_columns


def move(v, step):
    """Free generators start at 1, i.e. digit zero is 1."""
    return v[:-1] if v and v[-1] == -step else v+(step,)


def follow(v, labels):
    for i in labels:
        v = move(v, i)
    return v


def crop(path, l, r):
    v, w = path
    return follow(v, w[:l]), w[l:len(w)-r]


def span(w):
    marks = [j for j, x in enumerate(w) if x > 1]
    if len(marks) < 2:
        return 0
    return marks[-1]-marks[0]+1


def difference(path):
    v, w = path
    i = next(i for i, x in enumerate(w) if x != 1)
    j = max(i for i, x in enumerate(w) if x != 1)
    mid = follow(v, w[:i+1])
    result = {}
    for u, z in product((0, 1), repeat=2):
        w1 = list(w)
        if not u:
            w1[i] = 1
        if not z:
            w1[j] = 1
        v1 = follow(mid, [-x for x in reversed(w1[:i+1])])
        result[v1, tuple(w1)] = 1 if u == z else -1
    assert len(result) == 4 and result[path] == 1
    assert all(span(a) < span(w) for p, a in result if (p, a) != path)
    return result

def faces(b, m):
    count = trims = 0
    for s in range(2, m+1):
        for w in product(range(1, b+1), repeat=s):
            if not span(w):
                continue
            path = ((-2, 1, -2), w)
            D = difference(path)
            first = next(i for i, x in enumerate(w) if x != 1)
            last = max(i for i, x in enumerate(w) if x != 1)
            for l in range(s+1):
                for r in range(s-l+1):
                    target = crop(path, l, r)
                    out = Counter()
                    for p, sign in D.items():
                        out[crop(p, l, r)] += sign
                    expected = difference(target) if l <= first and last < s-r else {}
                    assert {p: x for p, x in out.items() if x} == expected
                    trims += 1
            count += 1
    print(f"b={b}, lengths through {m}: {count} fork differences, {trims} trims")


def subsets(n):
    return [S for j in range(n+1) for S in combinations(range(n), j)]


def compare(k, stop):
    q, *rest = k
    assert q == min(k) and gcd(*k) == 1
    n = len(rest)
    totals = {S: sum(rest[j] for j in S) for S in subsets(n)}
    for S, M in totals.items():
        if not S:
            continue
        w = M-1
        assert 0 <= w <= sum(k)-2
        for t in range(q):
            assert t+M > w
            assert all(t+M-rest[i] <= w for i in S)
    print(f"k={k}, {len(totals)-1} missing cube boundaries, checked modulo {q}")
    compute(k, totals, stop)

def compute(k, totals, stop):
    q, *rest = k
    n = len(rest)
    # Compute face matrices for every projected box in the width range.
    # Test vertex fibers directly by the two integer inequalities.
    cells = []
    for S, M in totals.items():
        for y in product(*(range(stop+(i not in S)) for i in range(n))):
            h = sum(x*a for x, a in zip(y, rest))
            for i in S:
                assert y[i] < stop
            cells.append((S, y, h, M))
    peak = [0]*(n+1)
    for w in range(sum(k)-1):
        cols = [[] for _ in range(n+1)]
        for S, y, h, M in cells:
            first, last = -(h//q), (w-h-M)//q
            assert (first <= last) == (h % q+M <= w)
            if first > last:
                continue
            v = {}
            for j, i in enumerate(S):
                T = S[:j]+S[j+1:]
                yy = list(y)
                yy[i] += 1
                v[T, y] = -(-1)**j
                v[T, tuple(yy)] = (-1)**j
            cols[len(S)].append(v)
        ranks = [reduce_columns(v) for v in cols]+[0]
        betti = [len(v)-ranks[j]-ranks[j+1] for j, v in enumerate(cols)]
        assert min(betti) >= 0 and betti[-1] == 0
        peak = list(map(max, peak, betti))
    print(f"  projected [0,{stop}]^{n}, {sum(k)-1} widths, coordinatewise max Betti {peak}")

if __name__ == "__main__":
    assert __debug__
    faces(2, 8)
    faces(3, 6)
    compare((1, 1, 6), 4)
    compare((2, 2, 3), 5)
    compare((3, 4, 5, 7), 4)
    compare((2, 3, 5, 7, 9), 3)
    compare((3, 4, 5, 6, 7), 3)
    compare((4, 5, 6, 7, 8, 9), 2)
    compare((5, 6, 7, 8, 9, 10, 11), 2)
    print("Every nonzero Smith factor in the finite boxes is one")
    print("All checks passed")
