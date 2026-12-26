"""Exact checks of A New Base Suspends the Universe. Standard library."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


def divisors(m):
    return [d for d in range(1, m+1) if not m % d]


def new_units(d):
    # Omit the last lift in every fiber of each prime power.
    ps = []
    n = d
    for p in range(2, d+1):
        if n % p:
            continue
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        ps.append((power, power//p))
    return [c for c in range(d) if gcd(c, d) == 1 and
            all(c % power < power-prev for power, prev in ps)]


def eliminate(columns):
    """Integer row/column operations. Require at most one final nonunit column."""
    rows, remaining = {}, []
    for col in columns:
        while True:
            piv = next((x for x in col if x in rows), None)
            if piv is None:
                break
            b = rows[piv]
            a = col[piv] * b[piv]
            for x, v in b.items():
                t = col.get(x, 0) - a*v
                if t:
                    col[x] = t
                else:
                    col.pop(x, None)
        if col:
            p = next((x for x in col if abs(col[x]) == 1), None)
            if p is not None:
                rows[p] = col
            else:
                remaining.append(col)
    # Earlier remainders may have entries on new pivot rows.
    if rows and remaining:
        def final_col(col):
            for p, b in rows.items():
                if p in col:
                    a = col[p] * b[p]
                    for x, v in b.items():
                        t = col.get(x, 0) - a*v
                        if t:
                            col[x] = t
                        else:
                            col.pop(x, None)
            return col
        rank, torsion = eliminate(map(final_col, remaining))
        return len(rows)+rank, torsion
    if remaining:
        assert len(remaining) == 1
        g = gcd(*remaining[0].values())
        return 1, [g] if g > 1 else []
    return len(rows), []


def rows(M):
    for d in divisors(M):
        for c in new_units(d):
            for k in divisors(M//d):
                yield d, c, k


def matches(n, M, d, c, k):
    return (d*k*n - c*M) % (d*M) == 0


def projection(M):
    cols = []
    tests = 0
    for d, c, k in rows(M):
        entries = {n: 1 for n in range(M) if matches(n, M, d, c, k)}
        assert len(entries) == k
        cols.append(entries)
        for b in divisors(M)[1:]:
            # Lower grid face survives iff k/b integral, upper iff dk divides M/b.
            for n in range(M):
                if k % b == 0:
                    lower = matches(n % (M//b), M//b, d, c, k//b)
                    assert lower == (n in entries)
                    tests += 1
                if (M//b) % (d*k) == 0:
                    upper = n % b == 0 and matches(n//b, M//b, d, c, k)
                    assert upper == (n in entries)
                    tests += 1
    assert len(cols) == M and eliminate(cols) == (M, [])
    return tests


def lift(y, a, cut, strict):
    z = cut + ((y-cut) % a)
    if z == cut and strict:
        z += a
    return z


def cut_checks(M):
    total = 0
    for b in divisors(M)[1:]:
        for a, y, cut in product([Fraction(2, 3), 3],
                                 range(-M, M+1), [Fraction(-1, 3), 0, 2]):
            for strict in [True, False]:
                z = lift(y, a, cut, strict)
                n = int(((y-z) % (a*M))/a)
                assert lift(y % (a*(M//b)), a, cut, strict) == z
                assert lift(y, a*b, cut, strict) == z + a*(n % b)
                if z == cut:
                    z2 = lift(y, a, cut, True)
                    assert z2 == z+a
                    assert ((y-z2) % (a*M))/a == (n-1) % M
                total += 1
    return total


def prism(M, a):
    assert gcd(M, a) == 1
    for n, j in product(range(M), range(a)):
        N = n + M*((j-n)*pow(M, -1, a) % a)
        m = (n-1) % M
        K = m + M*((j-1-m)*pow(M, -1, a) % a)
        assert K == (N-1) % (M*a)
        if j:
            assert N//a == K//a and 1+K % a == j
        else:
            assert K//a == (N//a-1) % M and 1+K % a == a
    return M*a


# Closed intervals of the integer grid in [-1,1]. Negative before positive.
CELLS = [(-1, -1), (0, 0), (1, 1), (-1, 0), (0, 1)]


def boundary(x):
    out = {}
    sign = 1
    for j, u in enumerate(x):
        if u < 3:
            continue
        out[x[:j]+(u-3,)+x[j+1:]] = -sign
        out[x[:j]+(u-2,)+x[j+1:]] = sign
        sign = -sign
    return out


def projective_plane():
    facets = ("012", "013", "024", "035", "045", "125", "134", "145", "234", "235")
    F = [set(range(6)) - set(map(int, s)) for s in facets]
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
    radices = [primes[i]*primes[-1]*prod(primes[j+6] for j, f in enumerate(F)
                                         if i in f) for i in range(6)]
    print("projective plane radices", radices)
    print("d =", prod(primes[6:]), "multiplicity =", prod(p-2 for p in primes[6:]))
    def V(h):
        return h + tuple(sum(h[i] for i in f) for f in F) + (sum(h),)
    t = (0,)*6 + (-1,)*10 + (0,)
    td = (0,)*16 + (1,)
    chains = [[] for _ in range(7)]
    for x in product(range(5), repeat=6):
        lo, hi = zip(*(CELLS[i] for i in x))
        if (any(i > j for i, j in zip(V(lo), t)) and
                any(i < j for i, j in zip(V(hi), td))):
            chains[sum(u >= 3 for u in x)].append(x)
    sizes = list(map(len, chains))
    ranks, torsion = [0], []
    for low, high in zip(chains, chains[1:]):
        universe = set(low)
        columns = []
        for x in high:
            d = boundary(x)
            assert set(d) <= universe
            check = Counter()
            for y, a in d.items():
                for z, b in boundary(y).items():
                    check[z] += a*b
            assert not any(check.values())
            columns.append(d)
        rank, tors = eliminate(columns)
        ranks.append(rank)
        torsion.append(tors)
    ranks.append(0)
    betti = [s-ranks[i]-ranks[i+1] for i, s in enumerate(sizes)]
    print("clamped J cells", sizes)
    print("boundary ranks", ranks[1:-1])
    print("ordinary Betti", betti, "torsion orders by degree", torsion)
    assert betti == [1, 0, 0, 0, 1, 0, 0]
    assert torsion == [[], [], [2], [], [], []]


if __name__ == "__main__":
    levels = list(range(1, 101))+[108, 120, 144, 180, 216]
    print(len(levels), "integral basis matrices,", sum(map(projection, levels)),
          "surviving grid face tests")
    print(sum(map(cut_checks, levels)), "section and cut checks")
    print(sum(prism(m, a) for m in levels for a in range(2, 21) if gcd(m, a) == 1),
          "prism label pairs")
    projective_plane()
