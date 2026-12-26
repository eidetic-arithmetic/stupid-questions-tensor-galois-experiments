"""Finite controls for The Two Ends of a Number. Standard Python 3.10+.

Direct cell ranks use packed mod-two vectors. The torus pairing, boundaries,
relative products and the Smith witnesses use only integer arithmetic.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt, prod


def choose(n, k):
    return list(combinations(range(n), k))


def rank_mod_two(columns):
    basis = {}
    for x in columns:
        while x:
            i = x.bit_length()-1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


class Links:
    def __init__(self, bases):
        self.b = bases
        self.r = len(bases)
        self.faces = {s: prod(bases[j] for j in s)
                      for k in range(self.r+1) for s in choose(self.r, k)}

    def ranks(self, low):
        """Use the original faces, without any cohomological splitting."""
        cells = [sum(self.faces[s] for s in choose(self.r, k)) for k in range(1, self.r+1)]
        ranks = [0]
        for k in range(2, self.r+1):
            offset = {}
            start = 0
            for f in choose(self.r, k-1):
                offset[f] = start
                start += self.faces[f]

            def columns():
                for s in choose(self.r, k):
                    maps = [(offset[f], self.faces[f], self.faces[s]//self.faces[f])
                            for f in combinations(s, k-1)]
                    for n in range(self.faces[s]):
                        yield sum(1 << (o + (n % a if low else n // b)) for o, a, b in maps)

            ranks.append(rank_mod_two(columns()))
        ranks.append(0)
        return cells, [v - ranks[i] - ranks[i+1] for i, v in enumerate(cells)]

    def relative_ranks(self):
        """Compute H*(simplex, K_d) for every divisor independently."""
        total = [0] * self.r
        n = prod(self.b)
        for d in sorted({e for a in range(1, isqrt(n)+1) if n % a == 0 for e in (a, n//a)}):
            faces = [[s for s in choose(self.r, k) if self.faces[s] % d == 0]
                     for k in range(1, self.r+1)]
            ranks = [0]
            for old, new in zip(faces, faces[1:]):
                ranks.append(rank_mod_two(sum(1 << i for i, a in enumerate(old)
                                              if set(a) <= set(b)) for b in new))
            ranks.append(0)
            phi = sum(gcd(a, d) == 1 for a in range(1, d+1))
            for i, row in enumerate(faces):
                total[i] += phi * (len(row) - ranks[i] - ranks[i+1])
        return total


PAIRS = ((2, 5), (3, 7))
BASES = (35, 14, 6, 15)


def one_form(pair, s, n):
    """On an edge, pull back the cocycle dual to one oriented K_{2,2} edge."""
    a, b = pair
    i, j = s
    sign = int(BASES[j] % b == 0) - int(BASES[i] % b == 0)
    return sign * int(n % a == n % b == 1)


def cup(s, n, a, b):
    m = BASES[s[0]] * BASES[s[1]]
    l = BASES[s[1]] * BASES[s[2]]
    return one_form(a, s[:2], n % m) * one_form(b, s[1:], n % l)


def check_cocycles():
    def evaluate(s, n):
        if len(s) == 2:
            return [one_form(a, s, n) for a in PAIRS]
        return [cup(s, n, a, b) for a, b in product(PAIRS, repeat=2)]

    for k in (3, 4):
        for s in choose(4, k):
            faces = [(s[:i] + s[i+1:], (-1)**i) for i in range(k)]
            data = [(sign, [evaluate(f, n) for n in range(prod(BASES[i] for i in f))])
                    for f, sign in faces]
            for n in range(prod(BASES[i] for i in s)):
                rows = [[sign * v for v in vals[n % len(vals)]] for sign, vals in data]
                assert all(sum(a) == 0 for a in zip(*rows))


def lifted(points):
    """An oriented simplex on digit pairs. Set unused higher digits to zero."""
    directions = [BASES.index(x[0]*y[0]) for x, y in points]
    assert len(set(directions)) == len(directions)
    signs = sum(x > y for x, y in combinations(directions, 2))
    s = tuple(sorted(directions))
    val = {}
    for point in points:
        for p, a in point:
            assert val.setdefault(p, a) == a
    modulus = prod(BASES[i] for i in s)
    n = 0
    for p, a in val.items():
        q = modulus
        while q % p == 0:
            q //= p
        n += a * q * pow(q, -1, modulus // q)
    return (s, n % modulus), (-1)**signs


def check_torus():
    loops = [[(p, 0), (q, 0), (p, 1), (q, 1)] for p, q in PAIRS]
    chain = Counter()
    for i, j in product(range(4), repeat=2):
        x, x1 = loops[0][i], loops[0][(i+1)%4]
        y, y1 = loops[1][j], loops[1][(j+1)%4]
        a, b, c, d = (x,y), (x1,y), (x1,y1), (x,y1)
        for triangle in [(a, b, c), (a, c, d)]:
            cell, sign = lifted(triangle)
            chain[cell] += sign
    assert len(chain) == 32
    boundary = Counter()
    for (s, n), count in chain.items():
        for i in range(3):
            f = s[:i] + s[i+1:]
            boundary[f, n % prod(BASES[j] for j in f)] += (-1)**i * count
    assert not any(boundary.values())
    pairs = [sum(c*cup(s, n, a, b) for (s, n), c in chain.items())
             for a, b in product(PAIRS, repeat=2)]
    assert pairs == [0, 1, -1, 0]
    print('32 oriented triangles, integral boundary zero, cup matrix', pairs)


def determinant(A):
    """Bareiss elimination with row exchanges."""
    M = [row[:] for row in A]
    sign, previous = 1, 1
    for k in range(len(M)-1):
        i = next(i for i in range(k, len(M)) if M[i][k])
        if k != i:
            M[k], M[i] = M[i], M[k]
            sign = -sign
        for i in range(k+1, len(M)):
            for j in range(k+1, len(M)):
                v = M[i][j]*M[k][k] - M[i][k]*M[k][j]
                assert v % previous == 0
                M[i][j] = v // previous
        previous = M[k][k]
    return sign * M[-1][-1]


def check_torsion():
    facets = [tuple(map(int, s)) for s in '012 013 024 035 045 125 134 145 234 235'.split()]
    edges = Counter(e for f in facets for e in combinations(f, 2))
    assert len(edges) == 15 and all(n == 2 for n in edges.values())
    links = {i: [set(f)-{i} for f in facets if i in f] for i in range(6)}
    for link in links.values():
        reached = set(link[0])
        for _ in range(5):
            for e in link:
                if reached & e:
                    reached |= e
        assert len(reached) == 5
    # Project cycles onto edges outside the spanning tree with center 0.
    matrix = [[sum((-1)**i for i in range(3) if f[:i]+f[i+1:] == e) for f in facets]
              for e in edges if 0 not in e]
    assert abs(determinant(matrix)) == 2
    ps = [2, 3, 5, 7, 11, 13]
    radices = [prod(p for i, p in enumerate(ps) if i not in f) for f in facets]
    assert gcd(*radices) == 1 and prod(radices) == 30030**5
    assert prod(p-1 for p in ps) == 5760
    # d divides a subproduct iff those facets have empty intersection.
    for k in range(1, 11):
        for s in choose(10, k):
            overlap = set.intersection(*(set(facets[i]) for i in s))
            assert bool(overlap) == (prod(radices[i] for i in s) % 30030 != 0)
    print('Projective plane, off-tree determinant 2, radices', *radices)
    print('Divisor 30030 supplies 5760 copies of Z/2 in reduced H_2')


def main():
    for b in [(2, 2), (2, 3), (2, 3, 5), (4, 6, 9), (6, 10, 15), (2, 2, 6), BASES]:
        links = Links(b)
        cells, low = links.ranks(True)
        assert (cells, low) == links.ranks(False)
        assert low == links.relative_ranks()
        print('Bases', b, 'cells', cells, 'both mod-2 Betti lists', low)
    check_cocycles()
    check_torus()
    check_torsion()
    for k in range(2, 5):
        ps = (2, 3, 5, 7, 11, 13, 17, 19)[:2*k]
        radices = [prod(s) for s in product(*zip(ps[::2], ps[1::2]))]
        assert len(radices) == 2**k and prod(radices) == prod(ps)**(2**(k-1))
        print(f'T^{k}: {len(radices)} bases, minimum product {prod(radices)}, '
              f'minimum sum {sum(radices)}, minimum largest {max(radices)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    main()
