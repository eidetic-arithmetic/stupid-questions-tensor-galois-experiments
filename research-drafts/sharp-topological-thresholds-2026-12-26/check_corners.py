"""Direct cohomology, box cohomology and corner gluing. Requires SymPy."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from check_suspension import divisors, new_units


@lru_cache(None)
def divs(n):
    return tuple(divisors(n))


def smith(columns):
    keys = sorted(set().union(*columns))
    if not keys:
        return len(columns), 0, []
    mat = Matrix([[col.get(i, 0) for i in keys] for col in columns])
    diagonal = smith_normal_form(mat, domain=ZZ).diagonal()
    nz = [abs(int(x)) for x in diagonal if x]
    return len(columns), len(nz), [x for x in nz if x > 1]


def stats(columns):
    """Split off all available unit pivots, then take an exact Smith form."""
    size, rank = len(columns), 0
    while columns:
        pivots, rest = {}, []
        for col in columns:
            col = {i: x for i, x in col.items() if x}
            while True:
                row = next((i for i in col if i in pivots), None)
                if row is None:
                    break
                vec = pivots[row]
                c = vec[row]*col[row]
                for i, a in vec.items():
                    col[i] = col.get(i, 0)-c*a
                    if not col[i]:
                        del col[i]
            if not col:
                continue
            row = next((i for i, x in col.items() if abs(x) == 1), None)
            if row is None:
                rest.append(col)
            else:
                pivots[row] = col
        if not pivots:
            _, nonunit_rank, torsion = smith(rest)
            return size, rank+nonunit_rank, torsion
        rank += len(pivots)
        # A later pivot can still act on an earlier nonunit column.
        for col in rest:
            for row, vec in pivots.items():
                if col.get(row, 0):
                    c = col[row]*vec[row]
                    for i, a in vec.items():
                        col[i] = col.get(i, 0)-c*a
        columns = rest
    return size, rank, []


def raw_stats(b, q):
    """Original cellular boundary in degree q."""
    cells = []
    for S in combinations(range(len(b)), q):
        M = prod(b[i] for i in S)
        for n in range(M):
            col = Counter()
            for j, i in enumerate(S):
                T = S[:j]+S[j+1:]
                col[T, n//b[i]] += (-1)**j
                col[T, n % (M//b[i])] -= (-1)**j
            cells.append(col)
    return stats(cells)


def box_stats(b, d, q):
    """Coboundary from degree q. At d=1 use [k]-k[1] to take the kernel."""
    cells = []
    r = len(b)
    for S in combinations(range(r), q):
        M = prod(b[i] for i in S)
        if M % d:
            continue
        for k in divs(M//d):
            if k == d == 1:
                continue
            col = Counter()
            for i in set(range(r))-set(S):
                T = tuple(sorted(S+(i,)))
                sign = (-1)**T.index(i)
                col[T, k] += sign
                col[T, k*b[i]] -= sign
                if d == 1:
                    col[T, b[i]] += sign*k
            cells.append(col)
    return stats(cells)


def primary(values):
    """For each prime power count how many cyclic orders it divides."""
    signature = Counter()
    for x, n in values.items():
        for p in divs(x)[1:]:
            if len(divs(p)) != 2:
                continue
            y = p
            while x % y == 0:
                signature[y] += n
                y *= p
    return signature


def summarize(b, check_raw=True):
    r, N = len(b), prod(b)
    total = [comb(r, q) for q in range(r+1)]
    torsion = [Counter() for _ in total]
    for d in divs(N):
        weight = len(new_units(d))
        if not weight:
            continue
        block = [box_stats(b, d, q) for q in range(r+1)]
        for q, (size, rank, tors) in enumerate(block):
            total[q] += weight*(size-rank-(block[q-1][1] if q else 0))
            if tors:
                torsion[q+1].update({x: n*weight for x, n in Counter(tors).items()})
    if check_raw:
        raw = [raw_stats(b, q) for q in range(r+2)]
        for q, (size, rank, tors) in enumerate(raw[:-1]):
            assert total[q] == size-rank-raw[q+1][1]
            assert primary(Counter(tors)) == primary(torsion[q])
    if all(gcd(x, y) == 1 for x, y in combinations(b, 2)):
        g = gcd(*(x-1 for x in b))
        assert total == [comb(r, q)+(q == r)*prod(x-1 for x in b) for q in range(r+1)]
        for q in range(r+1):
            pred = {g: comb(r-1, q-2)} if g > 1 and q > 1 else {}
            assert primary(torsion[q]) == primary(Counter(pred))
    return total, {q: dict(v) for q, v in enumerate(torsion) if v}


def interval(M, d, k, a, u, n):
    return int(a*M <= d*(k*n % M) < u*M)


def mark_checks(M):
    count = 0
    for d in divs(M)[1:]:
        points = new_units(d)
        for a, u in zip(points, points[1:]+[d]):
            for k in divs(M//d):
                for n in range(M):
                    x = interval(M, d, k, a, u, n)
                    y = interval(M, d, k, a, u, n-1)
                    assert x-y == (d*(k*n % M) == a*M)-(d*(k*n % M) == (u % d)*M)
                    for b in divs(M)[1:]:
                        if k % b == 0:
                            assert x == interval(M//b, d, k//b, a, u, n % (M//b))
                            count += 1
                        if M % (b*d*k) == 0:
                            assert x == interval(M//b, d, k, a, u, n//b)
                            count += 1
    return count


if __name__ == "__main__":
    print("surviving corner face tests", sum(mark_checks(m) for m in range(2, 121)))
    print("radices / free ranks from degree 0 / torsion {degree: {order: copies}}")
    for b in [(2,), (2, 3), (3, 3), (4, 8), (12, 18), (2, 3, 5), (3, 5, 7),
              (2, 3, 6), (2, 4, 8), (3, 3, 3), (4, 6, 9), (2, 2, 3, 3),
              (2, 3, 5, 7), (3, 3, 5, 5), (3, 5, 9)]:
        print(b, *summarize(b))
