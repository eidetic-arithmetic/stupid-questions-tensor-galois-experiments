"""Exact small witnesses for Stupid Questions. Standard library, Python 3.10+.
Run without -O. These checks do not test infinite or asymptotic assertions.
"""
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from collections import Counter
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    i = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(i + 1, len(a)):
            c = a[k][j] / a[i][j]
            a[k] = [x - c*y for x, y in zip(a[k], a[i])]
        i += 1
    return i


def indices():
    # Coordinates of products of (1+sqrt(e))/2 in the radical basis.
    def det(a):
        if len(a) == 1:
            return a[0][0]
        return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]])
                   for j, x in enumerate(a[0]) if x)

    def volume(ds, cols):
        n = len(ds)
        a = []
        for choice in range(1 << n):
            v = [F(1)] + [F(0)]*((1 << n)-1)
            for j, col in enumerate(cols):
                if (choice >> j) & 1:
                    w = [x/2 for x in v]
                    for i, x in enumerate(v):
                        w[i ^ col] += x*prod(d for k, d in enumerate(ds)
                                            if (i & col) >> k & 1)/2
                    v = w
            a.append(v)
        return abs(det(a))

    for ds in ((5, 13), (5, 13, 17)):
        n = len(ds)
        unit = volume(ds, [1 << i for i in range(n)])
        got = []
        for cols in combinations(range(1, 1 << n), n):
            val = volume(ds, cols)
            if val:
                wt = [sum(c >> k & 1 for c in cols) for k in range(n)]
                idx = val/unit
                assert idx == prod(d**((w-1)*(1 << (n-2))) for w, d in zip(wt, ds))
                got.append(idx)
        assert got.count(1) == 1
        if n == 2:
            assert got == [1, 5, 13]
        print("quadratic factors", ds, "unordered bases", len(got), "maximal", 1)


def fronts():
    state = [1]
    count = 0
    for t in range(81):
        assert state == [comb(t, r)*2**r*3**(t-r) for r in range(t+1)]
        for k in range(1, t+2):
            ell = t+2-k
            hits = [r for r, x in enumerate(state) if x % (2**k) and x % (3**ell)]
            assert hits == ([k-1] if gcd(comb(t, k-1), 6) == 1 else [])
            count += 1
        state = [2*x+3*y for x, y in zip([0]+state, state+[0])]
    print("two-prime first-contact tests", count)


def blocks():
    # Exact digits via integer square root. Only a diagnostic.
    for k in (2, 4, 8):
        m = 48
        x = isqrt(2 << (2*m*k)) - (1 << (m*k))
        digits = list(map(int, f"{x:0{m*k}b}"))
        a = [digits[i:i+m] for i in range(0, k*m, m)] + [[1]*m]
        assert rank(a) == k+1
        assert all(rank([row[:i]+row[i+1:] for row in a]) == k+1 for i in range(m))
    print("sqrt(2) rows 2,4,8 plus ones, length 48, each one-column deletion passed")


def prime(r):
    return r > 1 and all(r % j for j in range(2, isqrt(r)+1))


def leg(a, r):
    return pow(a, (r-1)//2, r)


def linking():
    old = (17, 89, 257)
    forms = dict(zip(combinations(old, 2), (-19, -23, 41)))
    assert all(p % 8 == 1 and prime(p) for p in old)
    for (p, q), x in forms.items():
        assert leg(p, q) == leg(q, p) == 1 and x*x-16*p == q and x % 4 == 1

    def bit(p, q, r):
        x = forms[p, q]
        a = next(j for j in range(1, r) if j*j % r == p % r)
        b, c = leg(x+4*a, r), leg(x-4*a, r)
        assert b == c and b in (1, r-1)
        return "0" if b == 1 else "1"

    assert bit(*old) == "0"
    got = {}
    for r in range(265, 6674, 8):
        if prime(r) and all(leg(p, r) == leg(r, p) == 1 for p in old):
            got.setdefault("".join(bit(p, q, r) for p, q in forms), r)
    assert [got[f"{i:03b}"] for i in range(8)] == [
        4297, 2297, 3793, 769, 6673, 2801, 4441, 1913]
    print("Redei slices after", old, sorted(got.items()))
    freq = Counter()
    hats = [0]*8
    for r in range(265, 4500, 8):
        if prime(r) and all(leg(p, r) == 1 for p in old):
            freq[int("".join(bit(p, q, r) for p, q in forms), 2)] += 1
            betas = [x+4*next(a for a in range(r) if a*a % r == p)
                     for (p, q), x in forms.items()]
            for j in range(8):
                v = prod(z for i, z in enumerate(betas) if j & (4 >> i))
                hats[j] += 1 if leg(v, r) == 1 else -1
    for j in range(8):
        assert hats[j] == sum((-1)**((j & x).bit_count())*freq[x] for x in range(8))
    assert 8*sum(v*v for v in freq.values()) == sum(v*v for v in hats)
    periods = Counter()
    for truth in product(range(2), repeat=8):
        h = sum(all(truth[i] == truth[i ^ j] for i in range(8)) for j in range(8))
        periods[8//h] += 1
    assert periods == {1: 2, 2: 14, 4: 56, 8: 184}
    print("slice Walsh counts", hats, "Boolean question indices", sorted(periods.items()))


def collisions():
    def cross(p, q, a, b):
        d, c = divmod(a+p*b, q)
        return c, d

    cases = 0
    for p in range(2, 15):
        for q in range(p, 19):
            rows, cols = Counter(), set()
            for a, b in product(range(p), range(q)):
                c, d = cross(p, q, a, b)
                assert (b, c) not in cols
                cols.add((b, c))
                rows[a, d] += 1
            h, s = divmod(q, p)
            assert sorted(rows.values()) == [h]*(p*(p-s))+[h+1]*(p*s)
            cases += 1
    for p, q, r in product(range(2, 7), repeat=3):
        for a, b, c in product(range(p), range(q), range(r)):
            u, v = cross(p, q, a, b)
            w, z = cross(p, r, v, c)
            left = (*cross(q, r, u, w), z)
            u, v = cross(q, r, b, c)
            w, z = cross(p, r, a, u)
            right = (w, *cross(p, q, z, v))
            assert left == right
    print("collision spectra", cases, "radix pairs and braid through radix 6")


def cycles():
    def parts(n, d=1):
        if not n:
            yield ()
        for j in range(d, n+1):
            for rest in parts(n-j, j):
                yield (j,)+rest

    def times(x, y):
        return tuple(sorted(d for i in x for j in y
                            for d in [lcm(i, j)]*gcd(i, j)))

    def fixed(x, k):
        return sum(d for d in x if k % d == 0)

    def root(x):
        cycles = []
        for d in range(1, sum(x)+1):
            g = isqrt(fixed(x, d))
            rem = g-fixed(cycles, d)
            if g*g != fixed(x, d) or rem < 0 or rem % d:
                return None
            cycles += [d]*(rem//d)
        return tuple(cycles)

    assert root((1, 3)) is None
    for n in range(1, 5):
        squares = {times(x, x): x for x in parts(n)}
        for y in parts(n*n):
            assert root(y) == squares.get(y)
    count = 0
    for n in range(1, 10):
        for x, y in combinations(parts(n), 2):
            L = lcm(*x, *y)
            div = [k for k in range(1, L+1) if L % k == 0]
            d = min(k for k in div if all(fixed(x, m) == fixed(y, m)
                                          for m in div if m % k == 0))
            assert d == next(e for e in range(1, L+1)
                             if times(x, (e,)) == times(y, (e,)))
            count += 1
    print("all square tests through size 16 on square sizes, erasing comparisons", count)



def orders():
    # Gaussian integers, powers of i represented by their exponent mod 4.
    from itertools import permutations

    def val(z):
        return ((1, 0), (0, 1), (-1, 0), (0, -1))[z % 4]

    def integral(perm, a, b):
        # Character basis on two signs, scaled by (5i)^u (i^a)^v.
        for u, v, r, s in product(range(2), repeat=4):
            k = sum((-1)**(u*(j//2)+v*(j%2)+r*(perm[j]//2)+s*(perm[j]%2))
                    for j in range(4))
            for z in val(r+a*s-u-b*v):
                if k*5**r*z % (4*5**u):
                    return False
        return True

    ok = [p for p in permutations(range(4))
          if integral(p, 0, 1) and integral(tuple(p.index(i) for i in range(4)), 1, 0)]
    # Complex conjugation flips just the R sign in A and both in B.
    conjugate = lambda p: tuple(p[j ^ 3] ^ 2 for j in range(4))
    assert ok and all(conjugate(p) in ok and p != conjugate(p) for p in ok)
    print("Gaussian lattice isomorphisms", len(ok), "minimum orbit", 2)

    # Evaluate two different gluings on split points.
    pq = ((0, 1), (2, 3))
    cross = ((0, 3), (2, 1))
    counts = [sum(all(x[i] == x[j] for i, j in pq + links)
                  for x in product(range(2), repeat=4)) for links in (pq, cross)]
    assert counts == [4, 2]
    print("split idempotent counts", counts)


def codes():
    def span(v):
        s = {0}
        for i in v:
            s |= {x ^ i for x in s}
        return frozenset(s)

    count = 0
    for n in range(2, 5):
        for k in range(2, n+1):
            seen = set()
            for v in combinations(range(1, 2**n), k):
                V = span(v)
                if V in seen or len(V) != 2**k or any(not any(x >> i & 1 for x in v)
                                                       for i in range(n)):
                    continue
                seen.add(V)
                prices = set()
                weights = []
                for w in combinations(V-{0}, k):
                    if span(w) == V:
                        a = tuple(sum(x >> i & 1 for x in w) for i in range(n))
                        prices.add(a)
                        weights.append(prod(p**(b-1) for p, b in zip((5, 13, 17, 29), a)))
                assert weights.count(min(weights)) == 1
                reps = []
                for i in range(n):
                    reps.append(next(j for j in range(i+1) if all(a[i] == a[j] for a in prices)))
                indep = {mask for mask in range(1 << n)
                         if len({reps[i] for i in range(n) if mask >> i & 1}) == mask.bit_count()
                         and any(all(a[i] == 1 for i in range(n) if mask >> i & 1)
                                 for a in prices)}
                circuits = [w for w in range(1, 1 << n) if w not in indep and
                            all((w ^ (1 << i)) in indep for i in range(n) if w >> i & 1)]
                assert V == {x for x in range(1 << n)
                             if all((x & w).bit_count() % 2 == 0 for w in circuits)}
                count += 1
    print("full-support codes reconstructed from prices", count)


def lifted_roots():
    def parts(n, lo=1):
        if not n:
            yield ()
        for i in range(lo, n+1):
            for v in parts(n-i, i):
                yield (i,)+v

    def slow(x, d):
        return tuple(sorted(a//gcd(a, d) for a in x for _ in range(gcd(a, d))))

    def square(x):
        return tuple(sorted(lcm(i, j) for i, j in product(x, repeat=2)
                            for _ in range(gcd(i, j))))

    def permitted(w, d):
        if w is None:
            return False
        for j, c in Counter(w).items():
            u = d
            while gcd(u, j) > 1:
                u //= gcd(u, j)
            if c % (d//u):
                return False
        return True

    cases = 0
    for n in range(1, 5):
        sq = {square(y): y for y in parts(n)}
        for x in parts(n*n):
            L = lcm(*x)
            answer = min(d for d in range(1, L+1)
                         if L % d == 0 and permitted(sq.get(slow(x, d)), d))
            direct = next(d for d in range(1, L+1) if any(
                sorted(lcm(i, d) for i in z for _ in range(gcd(i, d))) ==
                sorted(lcm(i, d) for i in x for _ in range(gcd(i, d))) for z in sq))
            assert answer == direct
            cases += 1
    print("minimum square-root multipliers by direct product", cases)


def moving():
    def dom(r, t, p):
        while r:
            if r % p > t % p:
                return False
            r, t = r//p, t//p
        return True
    for r in range(1, 33):
        periods = []
        good = []
        for p in (2, 3):
            u, y, n = 1, r, 1
            while y:
                u *= p
                n *= p-y % p
                y //= p
            periods.append(u)
            good.append(n)
        assert sum(dom(r, t, 2) and dom(r, t, 3) for t in range(prod(periods))) == prod(good)
    print("complete first-contact periods checked for r = 1..32")
    m = 32
    z = isqrt(2 << (2*m*m))-(1 << (m*m))
    digits = list(map(int, f"{z:0{m*m}b}"))
    a = [digits[i:i+m] for i in range(0, m*m, m)]
    assert rank(a) == m
    for i, j in combinations(range(m), 2):
        assert rank([[x for k, x in enumerate(row) if k not in (i, j)]
                     for row in a[:8]]+[[1]*(m-2)]) == 9
    print("sqrt(2) balanced rank 32, first 8 plus ones survive all 496 two-column deletions")


def inverse():
    count = 0
    for p in range(2, 9):
        for q in range(p+1, 11):
            if gcd(p, q) != 1:
                continue
            rows = []
            for i in range(p*q):
                b, a = divmod(i, p)
                d, c = divmod(i, q)
                rows.append([sgn*int(k == x) for sgn, x, m in
                             ((1, a, p), (1, b, q), (-1, c, q), (-1, d, p))
                             for k in range(1, m)])
            assert rank(rows) == 2*(p+q-2)-1
            count += 1
    print("one-dimensional inverse collision kernels", count)


def optics():
    # Three independent coordinate projections on the triangle.
    S = {1, 2, 4, 5}
    M = 24
    triangles = [(i, j, k) for i, j, k in product(range(M), repeat=3)
                 if j-i in S and k-j in S and k-i in {2*s for s in S}]
    for a, b in combinations(range(3), 2):
        assert len({(x[a], x[b]) for x in triangles}) == len(triangles)
    assert len(triangles) == sum(M-2*s for s in S)
    # All connected weighted triangles with a possible auxiliary hub.
    count = 0
    for edges in product((1, 2, 4), repeat=6):
        D = [[0]*4 for _ in range(4)]
        for (i, j), e in zip(combinations(range(4), 2), edges):
            D[i][j] = D[j][i] = e
        for k, i, j in product(range(4), repeat=3):
            D[i][j] = min(D[i][j], D[i][k]+D[k][j])
        P = D[0][1]+D[1][2]+D[2][0]
        radii = [P-2*D[(i+1)%3][(i+2)%3] for i in range(3)]
        assert sum(radii) == P
        f = [[max(0, r-2*x) for x in D[i]] for i, r in enumerate(radii)]
        for (i, j), e in zip(combinations(range(4), 2), edges):
            assert sum(abs(v[i]-v[j]) for v in f) <= 2*e
        count += 1
    print("three-ray networks", count, "isolated triangle labels", len(triangles))


def offspring():
    from operator import xor
    from functools import reduce
    A = [(1,1,7),(2,2,5),(4,4,1),(3,3,2),(3,6,3),(5,3,3),(5,5,7)]
    B = [(5,5,4),(6,6,3),(2,1,2),(4,4,4),(5,3,5),(3,2,7),(4,7,5)]

    def mul(x, y):
        z = reduce(xor, (x << i for i in range(3) if y >> i & 1), 0)
        for i in (1, 0):
            if z >> (3+i) & 1:
                z ^= 11 << i
        return z

    def table(a, b, c):
        return sum(c << (3*(8*x+y)) for x, y in product(range(8), repeat=2)
                   if (x & a).bit_count() % 2 and (y & b).bit_count() % 2)

    pure = {table(*t) for t in product(range(1, 8), repeat=3)}
    T = sum(mul(x, y) << (3*(8*x+y)) for x, y in product(range(8), repeat=2))
    for P in (A, B):
        assert all((table(*u) ^ table(*v)) not in pure for u, v in combinations(P, 2))
    values = [0]
    ranks = []
    for t in A+B:
        v = table(*t)
        values += [x ^ v for x in values]
        ranks.append(len(set(values)).bit_length()-1)
    assert ranks == [1,2,3,4,5,6,7,8,8,9,10,11,12,12]
    winners = {i for i, x in enumerate(values) if x == T}
    child = 15+(3 << 7)
    assert winners == {127, 127 << 7, child, 16383 ^ child}
    print("F8 valid inherited lengths", sorted(i.bit_count() for i in winners),
          "of", len(values), "subsets on 64 inputs")


def fossils():
    for p in (5, 7, 11):
        for a in range(1, 7):
            h = p**a
            u, v, w = (h, h-1), (h+1, h), (h, -h)
            assert u[0]*v[1]-u[1]*v[0] == 1
            for i in range(2):
                assert u[i]*(2*h*h+h)+v[i]*(h-2*h*h) == w[i]
                assert (w[i]-h*(u[i]+v[i])) % (h*h) == 0
            t = (h-2*h*h) % (p*h*h)
            assert min(t, p*h*h-t) > 2*(h+1)
    print("shared transition height jumps", 18)


def laws(p):
    n = len(p)
    out = []
    for i, j in product(range(n), repeat=2):
        if (i, j) <= (p[i], p[j]):
            out.append((i, j, [k for k in range(n) if (i, j) != (p[i], p[j]) or k == p[k]]))
    M = [[0]*n for _ in p]
    a = b = c = 0
    for v in product(*(z[2] for z in out)):
        for k, (i, j, _) in zip(v, out):
            M[i][j] = k
            M[p[i]][p[j]] = p[k]
        a += 1
        if all(M[M[i][j]][k] == M[i][M[j][k]] for i, j, k in product(range(n), repeat=3)):
            b += 1
            if all(M[i][j] == M[j][i] and M[i][i] == i for i, j in product(range(n), repeat=2)):
                c += 1
    return a, b, c


def recognition():
    for p, expected in [((1, 0, 3, 2), (65536, 48, 0)), ((0, 1, 3, 2), (65536, 132, 6))]:
        assert laws(p) == expected
        print("involution", p, "all, associative, semilattice", expected)



def shadows():
    def projections(a, j):
        return tuple(((a >> i) & 1) + ((a >> (i ^ (1 << z))) & 1)
                     for z in range(j) for i in range(1 << j) if not (i >> z & 1))

    def total(a):
        s = 0
        while a:
            s += a % 8
            a //= 8
        return s

    for j in range(1, 5):
        seen = {}
        for a in range(1 << (1 << j)):
            k = projections(a, j)
            if k in seen:
                b = seen[k]
                assert total(a) != total(b)
                assert abs(a-b) == prod((1 << (1 << z))-1 for z in range(j))
            seen[k] = a
        assert len(seen) == (1 << (1 << j))-1
    print("binary shadows and octal digit sums exhaustive through 16 bits")


if __name__ == "__main__":
    indices()
    fronts()
    blocks()
    linking()
    collisions()
    cycles()
    orders()
    codes()
    lifted_roots()
    moving()
    inverse()
    optics()
    offspring()
    fossils()
    recognition()
    shadows()
