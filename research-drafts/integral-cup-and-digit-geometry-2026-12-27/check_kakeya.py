"""The Machine That Had to Contain a Kakeya Set. No external packages."""
from itertools import product
from fractions import Fraction


def rational_rank(rows):
    basis = {}
    for row in rows:
        r = [Fraction(x) for x in row]
        for j in range(len(r)):
            v = r[j]
            if not v:
                continue
            if j in basis:
                r = [x-v*y for x, y in zip(r, basis[j])]
            else:
                basis[j] = [x/v for x in r]
                break
    return len(basis)


def plane(q, d):
    # F_4 is {0,1,z,1+z} with z^2=z+1. Otherwise q is prime.
    p, basis = (2, (1, 2)) if q == 4 else (q, (1,))

    def add(x, y):
        return x ^ y if q == 4 else (x+y) % q

    def sub(x, y):
        return x ^ y if q == 4 else (x-y) % q

    def mul(x, y):
        if q == 4:
            return ((0, 0, 0, 0), (0, 1, 2, 3),
                    (0, 2, 3, 1), (0, 3, 1, 2))[x][y]
        return x*y % q

    def trace(x):
        return add(x, mul(x, x)) if q == 4 else x

    field = range(q)
    names = (0,)+basis
    slopes = list(product(field, repeat=d))
    b = len(slopes)
    columns = [(j, beta) for j in range(d) for beta in basis]
    # Place the distinguished unmarked digit first.
    columns = [None]*(b-len(columns))+columns
    assert columns[0] is None

    def read(v, y):
        if columns[y] is None:
            return 0
        j, beta = columns[y]
        return mul(beta, v[j])

    def intercept(v):
        if q == 2 and d % 2 == 0:
            return v[:d//2]+(0,)*(d//2)
        return tuple(mul(x, x) for x in v)

    def point(t, v):
        return t, tuple(add(x, mul(t, y)) for x, y in zip(intercept(v), v))

    states = {point(t, v) for v in slopes for t in field}

    def step(z, i, y):
        t, u = z
        return point(sub(t, i), slopes[y]), trace(read(u, y))

    num = 0
    for z, x, y in product(states, range(b), range(b)):
        f = read(slopes[x], y)
        for i in names:
            for j in names:
                u, a = step(z, i, x)
                v, c = step(u, j, y)
                uu, aa = step(z, j, x)
                vv, cc = step(uu, i, y)
                assert v == vv
                assert (a+c-aa-cc) % p == trace(mul(sub(j, i), f))
                num += 1
    rows = []
    for x, t in product(slopes, field):
        rows.append([int(add(t, read(x, y)) == u)
                     for y in range(b) for u in field])
    r = rational_rank(rows)
    assert 1+(d+1)*(q-1) <= r <= 1+(len(basis)*d+1)*(q-1)
    if q != 4:
        assert r == 1+(d+1)*(q-1)
    if d == 1:
        assert len(states) == q*(q+1)//2
    if q == 2 and d % 2 == 0:
        assert len(states) == 2**(d//2+1)
    print(q, d, b, len(states), num, r)


def signed_four():
    rows = []
    for i, j in product(range(4), repeat=2):
        row = [0]*12
        row[i] = 1
        row[j+4] = 1 if i == j else -1
        row[8+(i ^ j)] = -1 if i == j or min(i, j) == 0 else 1
        rows.append(row)
    assert rational_rank(rows) == 8
    assert rational_rank([[abs(v) for v in row] for row in rows]) == 10
    print("F_4 plane: signed rank 8, all ones on the same support rank 10")

def ternary():
    # Exact minimum for the nine slopes. Translate slope zero to height zero.
    # Each mask records one horizontal slice. Use the analytic upper bound 12.
    V = list(product(range(3), repeat=2))

    def point(z, v, t):
        return 1 << V.index(tuple((a+t*b) % 3 for a, b in zip(z, v)))

    choices = [tuple(tuple(point(z, v, t) for t in range(3)) for z in V)
               for v in V[1:]]
    visited = 0

    def visit(i, a, b, c):
        nonlocal visited
        visited += 1
        if a.bit_count()+b.bit_count()+c.bit_count() >= 12:
            return
        if i == len(choices):
            raise AssertionError("smaller arrangement")
        for x, y, z in choices[i]:
            visit(i+1, a | x, b | y, c | z)

    visit(0, 1, 1, 1)
    print("F_3^3 almost Kakeya: no union below 12. Nodes visited", visited)


if __name__ == "__main__":
    assert __debug__
    print("q d digits states ordered_tests incidence_rank")
    for qd in [(2, 1), (2, 2), (2, 4), (3, 1), (3, 2), (4, 1), (4, 2),
               (5, 1), (7, 1)]:
        plane(*qd)
    signed_four()
    ternary()
