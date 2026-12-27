"""Finite and symbolic controls for Eight.tex. Python 3.10+, SymPy 1.14."""
from itertools import combinations, product
from random import Random

import sympy as sp


def parity(idx):
    return (-1)**sum(i > j for i, j in combinations(idx, 2))


def three(n, terms, x):
    """Matrix with entries T(x,e_i,e_j), using zero-based indices."""
    a = [[0]*n for _ in range(n)]
    for c, i, j, k in terms:
        for u, v, w in ((i, j, k), (j, k, i), (k, i, j)):
            a[v][w] += x[u]*c
            a[w][v] -= x[u]*c
    return a


def pf(a, r):
    if not r:
        return 1
    i, *tail = r
    return sum((-1)**j * a[i][v] * pf(a, tail[:j]+tail[j+1:])
               for j, v in enumerate(tail))


def pf_vector(a):
    return [sp.expand((-1)**i*pf(a, [j for j in range(len(a)) if j != i]))
            for i in range(len(a))]


def bivector(a, l):
    """Volume dual of (A^2 / 2) wedge l."""
    out = sp.zeros(7)
    for i, j in combinations(range(7), 2):
        r = [k for k in range(7) if k not in (i, j)]
        z = sum((-1)**a0*l[k]*pf(a, r[:a0]+r[a0+1:])
                for a0, k in enumerate(r))
        out[i, j] = sp.expand(parity([i, j]+r)*z)
        out[j, i] = -out[i, j]
    return out


def check_cone():
    x = sp.symbols("x:7")
    terms = [(1, 0, i, i+3) for i in range(1, 4)]
    terms += [(1, 1, 2, 3), (1, 4, 5, 6)]
    a = three(7, terms, x)
    p = pf_vector(a)
    q = sp.cancel(p[0]/x[0])
    assert all(sp.expand(q*xi-pi) == 0 for xi, pi in zip(x, p))
    assert sp.hessian(q, x).rank() == 7
    print("Split seven-space   Pfaffian quotient =", q)
    # Omega = dx1 wedge dx5.  The linear form dx1 tests a mixed term.
    b = bivector(a, [0, -x[5], 0, 0, 0, x[1], 0])
    bad = bivector(a, [0, -x[2], x[1], 0, 0, 0, 0])
    f = bivector(a, [0, 1, 0, 0, 0, 0, 0])
    assert all(sp.expand(x[i]*b[j, k]+x[j]*b[k, i]+x[k]*b[i, j]) == 0
               for i, j, k in combinations(range(7), 3))
    for z in (b, f):
        assert all(sp.reduced(sp.expand(e), [q], *x)[1] == 0 for e in sp.Matrix(a)*z)
    # Use a good point on the x1-axis as projection center.
    assert any(e.subs(dict(zip(x, [0, 1, 0, 0, 0, 0, 0]))) != 0 for e in b)
    rem = q.subs(x[1], 0)
    chart = [xi*x[4] for xi in x]
    chart[1] = sp.cancel(-rem*x[4]/q.diff(x[1]))
    sub = dict(zip(x, chart))
    assert sp.expand(q.xreplace(sub)) == 0
    pulled = [sp.expand(e.xreplace(sub)) for e in b]
    assert sp.gcd_list(pulled) == 1
    # The same projection center is bad for dx1 wedge dx2.
    assert all(sp.expand(e.xreplace(sub)).subs(x[4], 0) == 0 for e in bad)
    print("Cubic and mixed bivectors   kernel identities =", 2*7*7,
          "  projective gcd = 1")


def rank(a, p):
    if not a:
        return 0
    rows = [[c % p for c in row] for row in a]
    k = 0
    for i in range(len(rows[0])):
        j = next((j for j in range(k, len(rows)) if rows[j][i]), None)
        if j is None:
            continue
        rows[k], rows[j] = rows[j], rows[k]
        pivot = rows[k]
        inv = pow(pivot[i], -1, p)
        for j in range(k+1, len(rows)):
            if rows[j][i]:
                t = rows[j][i]*inv
                rows[j] = [(c-t*b) % p for c, b in zip(rows[j], pivot)]
        k += 1
    return k


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def row_times(x, a):
    return [dot(x, col) for col in zip(*a)]


def check_rank_two(p):
    # epsilon,a,b,W_5. All three types of delta and two different pencils.
    count = low = outside = 0
    rng = Random(20261227)
    for delta in ([], [(1, 3, 4, 5)], [(1, 3, 4, 5), (1, 3, 6, 7)]):
        for trial in range(2):
            terms = [(1, 0, 1, 2)] + delta
            for i in (1, 2):
                terms.extend((rng.randrange(p), i, j, k)
                             for j, k in combinations(range(3, 8), 2))
            sigma, rho = (three(8, terms, [int(i == j) for i in range(8)])
                          for j in (1, 2))
            for x in product(range(p), repeat=8):
                r, u, v, *w = x
                a = three(8, terms, x)
                actual = rank(a, p)
                d = [row[3:] for row in a[3:]]
                if u or v:
                    assert actual == 2 + rank(d, p)
                    outside += 1
                else:
                    s = row_times(x, sigma)[3:]
                    t = row_times(x, rho)[3:]
                    dr = rank(d, p)
                    both = rank(d + [s, t], p)
                    if dr == 0:
                        small = both <= 1
                    elif dr == 2:
                        small = both == dr and all(
                            (r*d[i][j]-s[i]*t[j]+s[j]*t[i]) % p == 0
                            for i, j in combinations(range(5), 2))
                        assert (actual <= 4) == (both <= 3)
                    else:
                        small = False
                        assert sum(rank(three(8, terms, [z, *x[1:]]), p) == 4
                                   for z in range(p)) == 1
                    assert (actual <= 2) == small
                    low += small
                count += 1
    assert count == 6*p**8 and outside == 6*(p*p-1)*p**6
    print(f"Rank-two normal form   p = {p}   columns = {count}"
          f"   outside = {outside}   inside of rank at most two = {low}")



def null_vectors(a, p):
    """All right null vectors, with pivots chosen over the prime field."""
    rows = [[c % p for c in r] for r in a]
    pivots, free = [], []
    n = len(a[0])
    for i in range(n):
        j = len(pivots)
        k = next((k for k in range(j, len(a)) if rows[k][i]), None)
        if k is None:
            free.append(i)
            continue
        pivots.append(i)
        rows[k], rows[j] = rows[j], rows[k]
        inv = pow(rows[j][i], -1, p)
        rows[j] = [c*inv % p for c in rows[j]]
        for k in range(len(a)):
            if k != j and rows[k][i]:
                rows[k] = [(x-rows[k][i]*y) % p for x, y in zip(rows[k], rows[j])]
    for z in product(range(p), repeat=len(free)):
        v = [0]*n
        for i, t in zip(free, z):
            v[i] = t
        for j, i in enumerate(pivots):
            v[i] = -dot(rows[j], v) % p
        yield tuple(v)


def check_net(p):
    # A tensor B0 with 2x2 entries (0,1 ; 2,3). Then two diagonal
    # entries and the common off-diagonal entry of a symmetric form.
    net = [(1, 4, 0, 1), (1, 5, 2, 3), (1, 6, 0, 3), (-1, 6, 1, 2)]
    total = dependent = zero = 0
    for x in product(range(p), repeat=7):
        m = three(7, net, x)
        for y in null_vectors(m, p):
            total += 1
            if not any(x) or any(all((c*a-b) % p == 0 for a, b in zip(x, y))
                                 for c in range(p)):
                dependent += 1
                continue
            rows = (x[:2], x[2:4], y[:2], y[2:4])
            j = next((i for i in range(2) if any(r[i] for r in rows)), None)
            if j is None:
                zero += 1
                continue
            assert all((a*d-b*c) % p == 0 for (a, b), (c, d) in combinations(rows, 2))
            a, b, c, d = [r[j] for r in rows]
            v, w = x[4:], y[4:]
            assert (v[0]*c+v[2]*d-w[0]*a-w[2]*b) % p == 0
            assert (v[2]*c+v[1]*d-w[2]*a-w[1]*b) % p == 0
    # Compare counts with the parametrization using each projective line
    # of B0 once and with the v,w-only pairs removed on every chart.
    # For a chosen line, nonzero a gives two independent rows on (c,w).
    # If a=0 and c!=0 instead, there are two independent rows on v.
    expected = p**6 + (p+1)*((p**2-1)*p**3*p**3 + (p**2-1)*p**3*p)
    # Include dependent pairs whose first or second P component has rank two.
    inv_gl = (p**2-1)*(p**2-p)
    expected += inv_gl*p**3*(p+1)
    assert total == expected
    assert dependent == p**7 + (p**7-1)*p
    assert zero == p**6 - p**3 - (p**3-1)*p
    print(f"Split net   p = {p}   null pairs = {total}   independent = {total-dependent}")


def check_dual():
    # Extra radical of rank three, all cross pairings allowed.
    from check_seven import three_form
    # Seven uses interlaced triples. Here the ordinary triple comes first.
    order = [0, 3, 1, 4, 2, 5]
    terms = [(c, order[i], order[j], order[k]) for c, i, j, k in three_form(0)]
    rng = Random(314159)

    def vec():
        return sp.Matrix([rng.randrange(-7, 8) for _ in range(3)])

    for trial in range(120):
        m, n = (rng.randrange(-3, 4) for _ in range(2))
        v, b, r, t = (vec() for _ in range(4))
        x, y = (m*v).col_join(b).col_join(r), sp.zeros(3, 1).col_join(n*v).col_join(t)
        omega = sp.Matrix(9, 9, lambda i, j: rng.randrange(-5, 6))
        omega -= omega.T
        assert sp.Matrix(three(9, terms, x))*y == sp.zeros(9, 1)
        q = (v.T*omega[:3, 3:6]*v)[0]
        l, c, h, j = v.T*omega[:3, 6:], omega[3:6, 3:6], omega[3:6, 6:], omega[6:, 6:]
        calc = m*(n*q+(l*t)[0]) + b.dot(n*c*v+h*t) + r.dot(-n*h.T*v+j*t)
        assert (x.T*omega*y)[0] == calc
    print(f"Dual numbers plus three radical coordinates   pairings = {trial+1}")


def check_six_split():
    x = sp.symbols("x:7")
    base = [(1, 0, i, i+3) for i in (1, 2, 3)]
    vol = [(1, 1, 2, 3)]
    nil = [(1, 4, 2, 3), (1, 5, 3, 1), (1, 6, 1, 2)]
    pencil = [(1, 0, 1, 2), (1, 0, 3, 4), (1, 1, 5, 6)]
    ranks = []
    for terms in (base, base+vol, pencil, base+nil, base+vol+[(1, 4, 5, 6)]):
        vec = pf_vector(three(7, terms, x))
        q = sp.cancel(vec[0]/x[0])
        assert all(sp.expand(xi*q-vi) == 0 for xi, vi in zip(x, vec))
        ranks.append(sp.hessian(q, x).rank())
    assert ranks == [1, 1, 2, 4, 7]
    print("Seven essential coordinates   representative quadric ranks =", *ranks)


if __name__ == "__main__":
    check_cone()
    check_six_split()
    check_dual()
    for prime in (2, 3):
        check_rank_two(prime)
        check_net(prime)
