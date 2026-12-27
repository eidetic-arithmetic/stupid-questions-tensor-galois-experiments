"""Test How Much Phase Can a Braid Hide? Requires adjacent checks and SymPy."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod

from sympy import Matrix

from check_corners import primary, stats, summarize
from check_exchange import primes, valuation


def components(steps, w):
    unseen = set(range(w+1))
    count = 0
    while unseen:
        todo = [unseen.pop()]
        count += 1
        while todo:
            n = todo.pop()
            for k in steps:
                for m in (n+k, n-k):
                    if m in unseen:
                        unseen.remove(m)
                        todo.append(m)
    return count


def power(b, k):
    return (b-1)*(len(k)-1)+(b-1)**2*sum(
        b**(s-2)*(components(k, s-3)+sum(j > s-2 for j in k)-1)
        for s in range(2, sum(k)+1))


def index(rows):
    # The rows store a prime followed by its vector across the list.
    sides = Counter()
    for p, row in rows:
        e = gcd(*row)
        side = tuple(n//e for n in row)
        sides[side] = (sides[side] or 1)*p**e
    assert len(sides) == 2
    (x, u), (y, v) = sides.items()
    det = gcd(*(abs(x[i]*y[j]-x[j]*y[i]) for i, j in combinations(range(len(x)), 2)))
    return det*(u-1)*(v-1)


def check(b, direct=True):
    r, G, g = len(b), gcd(*b), gcd(*(x-1 for x in b))
    rows = [(p, tuple(valuation(x, p) for x in b)) for p in primes(prod(b))]
    h = Matrix([row for _, row in rows]).rank()
    betti, tors = summarize(b, check_raw=direct)
    kappa = betti[2]-comb(r, 2)
    c = 0 if h == 1 else r-1-(h == 2)
    assert primary(tors.get(3, {})) == primary(Counter({g: c}))
    assert (kappa == 0) == (G == 1 and h >= 3)
    if h == 1:
        e = [gcd(*row) for _, row in rows]
        base = prod(p**a for a, (p, _) in zip(e, rows))
        k = tuple(x//e[0] for x in rows[0][1])
        assert kappa == power(base, k)
    elif h == 2 and G == 1:
        assert kappa == index(rows)
    else:
        assert kappa >= (G-1)**2
        if h >= 3 and all(any(row[i] and not min(row) for _, row in rows)
                          for i in range(r)):
            assert kappa == (G-1)**2
    return h, kappa, g**c


def table(b):
    G = gcd(*b)
    pairs = list(combinations(range(len(b)), 2))
    letters = {(i, x): Counter() for i, B in enumerate(b) for x in range(B)}
    basis = {(u, v): Counter() for u, v in product(range(1, G), repeat=2)}
    for i, j in pairs:
        for n in range(b[i]*b[j]):
            c, a = divmod(n, b[i])
            f, d = divmod(n, b[j])
            key = (i, j, n)
            letters[i, a][key] += 1
            letters[j, c][key] += 1
            letters[j, d][key] -= 1
            letters[i, f][key] -= 1
            x, y = a//(b[i]//G), c % G
            z, w = d//(b[j]//G), f % G
            if x and y:
                basis[x, y][key] += 1
            if z and w:
                basis[z, w][key] -= 1
    gauges = list(letters.values())
    _, rank0, tors0 = stats(gauges)
    _, rank1, tors1 = stats(gauges+list(basis.values()))
    assert rank1-rank0 == (G-1)**2 and tors0 == tors1
    tests = 0
    for f in basis.values():
        for i, j, k in combinations(range(len(b)), 3):
            for n in range(b[i]*b[j]*b[k]):
                assert (f[j, k, n//b[i]]-f[j, k, n % (b[j]*b[k])]
                        -f[i, k, n//b[j]]+f[i, k, n % (b[i]*b[k])]
                        +f[i, j, n//b[k]]-f[i, j, n % (b[i]*b[j])]) == 0
                tests += 1
    print(b, "extra independent table columns", rank1-rank0, "braid tests", tests)


if __name__ == "__main__":
    hist = Counter()
    for r, max_b in [(2, 12), (3, 8), (4, 5)]:
        for b in combinations_with_replacement(range(2, max_b+1), r):
            hist[check(b)[0]] += 1
    print("all sorted lists in the indicated ranges, direct and box matrices")
    print("length 2 through base 12, length 3 through 8, length 4 through 5")
    print("total", sum(hist.values()), "by rank", dict(sorted(hist.items())))
    print("list / valuation rank / extra dimension / number of components")
    for b in [(2, 3, 5), (3, 5, 7), (2, 3, 6), (3, 5, 9), (2, 4, 8),
              (6, 10, 14), (4, 6, 9), (3, 9, 15), (5, 9, 13), (6, 36, 6),
              (4, 8, 16), (2, 12, 20), (2, 3, 4, 6), (4, 6, 9, 12)]:
        print(b, *check(b, direct=prod(b) <= 1000))
    for b in [(6, 10, 14), (6, 9, 15), (4, 12, 20), (9, 15, 21),
              (6, 12, 18), (2, 12, 20)]:
        table(b)
