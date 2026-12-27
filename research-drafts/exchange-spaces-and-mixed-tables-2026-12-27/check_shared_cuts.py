"""Exact checks for §8 in Every Matrix Forgets a Word, over F_101."""
from functools import cache
from itertools import product
from math import comb, isqrt


@cache
def counts(n, g):
    if g == 1:
        return ((n,),)
    return tuple((j,)+tail for j in range(n+1) for tail in counts(n-j, g-1))


def species(t):
    return tuple(i for i, n in enumerate(t) for _ in range(n))


def coefficient(labels, b, w, d):
    # Represent a unit scalar by an exponent in the group F_101^*.
    n = len(w)
    l = n//2
    a, c = labels[tuple(w.count(i) for i in range(3))]
    cost = sum((i+1)*(j+5) for p, i in enumerate(w) for j in w[p+1:] if i < j)
    for h in range(1, n):
        if h < l:
            cost += sum(f(i, d[h-1], d[h]) for i in w[:h])
        else:
            cost -= sum(f(i, d[h-1], d[h]) for i in w[h:])
    return (a, d[:l]), (c, d[l:]), cost


def f(i, x, y):
    return (i+1)*(x+y+3)*(x*(i+3)-5*y)


def insert(matrix, row, col, exp):
    entries = matrix.setdefault(row, {})
    assert col not in entries
    entries[col] = pow(2, exp, 101)


def rank(matrix):
    basis = {}
    for row in matrix.values():
        row = row.copy()
        while row:
            j = min(row)
            if j not in basis:
                c = pow(row[j], -1, 101)
                basis[j] = {k: v*c % 101 for k, v in row.items()}
                break
            c = row[j]
            for k, v in basis[j].items():
                a = (row.get(k, 0) - c*v) % 101
                if a:
                    row[k] = a
                else:
                    row.pop(k, None)
    return len(basis)


def big_matrix(b, n, j, labels):
    out = {}
    for u, v in product(counts(j, 3), counts(n-j, 3)):
        w = species(u)+species(v)
        for d in product(range(b), repeat=n):
            a, c, exp = coefficient(labels, b, w, d)
            insert(out, (a, u, d[:j]), (c, v, d[j:]), exp)
    return out


def big_test(b, n):
    l = n//2
    M = 1+isqrt(len(counts(n, 3))-1)
    labels = {t: divmod(i, M) for i, t in enumerate(counts(n, 3))}
    positions = set()
    for t in labels:
        w = species(t)
        for d in product(range(b), repeat=n):
            p = coefficient(labels, b, w, d)[:2]
            assert p not in positions
            positions.add(p)
    for w in product(range(3), repeat=n):
        for d in product(range(b), repeat=n):
            a, c, e = coefficient(labels, b, w, d)
            for h, (i, k) in enumerate(zip(w, w[1:])):
                if i < k:
                    ww = w[:h]+(k, i)+w[h+2:]
                    aa, cc, ee = coefficient(labels, b, ww, d)
                    assert (a, c) == (aa, cc)
                    assert e-ee == (i+1)*(k+5)+f(i, *d[h:h+2])-f(k, *d[h:h+2])
    ranks = []
    for j in range(n+1):
        r = rank(big_matrix(b, n, j, labels))
        if j <= l:
            assert r <= b*M*comb(j+2, 2)*b**(l-j)
        if j >= l:
            assert r <= b*M*comb(n-j+2, 2)*b**(j-l)
        ranks.append(r)
    print("largest", b, "length", n, "units", len(positions), "ranks", *ranks)
    return labels, ranks


def mixed_test():
    # Add species 2 and 3 to three species of size 4.
    # Use zero cross phases. Test mixed-radix *linear interchange*
    # via unphased largest species as well, to meet the cube condition.
    b, n = 4, 3
    l = n//2
    M = 1+isqrt(len(counts(n, 3))-1)
    labels = {t: divmod(i, M) for i, t in enumerate(counts(n, 3))}

    def test(k, w, j):
        D = 2**w[0]*3**w[1]
        total = 2**k[0]*3**k[1]
        left = 2**(k[0]//2)*3**(k[1]//2)
        mat = {}
        for u, v in product(counts(j, 3), counts(n-j, 3)):
            ij = labels[tuple(x+y for x, y in zip(u, v))]
            for z in range(total*b**n):
                # Products in their natural order. The reading is unchanged.
                q, x = divmod(z, D*b**j)
                r, a = divmod(z, left*b**l)
                insert(mat, (ij[0], a, u, x), (ij[1], r, v, q), 0)
        return rank(mat)

    big = [test((0, 0), (0, 0), j) for j in range(n+1)]
    k = (2, 2)
    for w in product(range(3), repeat=2):
        d = 2**abs(w[0]-1)*3**abs(w[1]-1)
        rs = [test(k, w, j) for j in range(n+1)]
        assert all(r <= d*v for r, v in zip(rs, big))
        print("smaller", w, "ranks", *rs, "limit", *(d*v for v in big))


if __name__ == "__main__":
    assert __debug__
    for n in range(7):
        big_test(2, n)
    big_test(3, 4)
    mixed_test()
