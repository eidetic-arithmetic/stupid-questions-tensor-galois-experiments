"""Signed powers, the labelling involution and product tests in Twins.tex.

Use Diagram(model).table(positive, negative) with a mixed_bases model.
Table keys (a,b,k) specify t^a u^b omega^k. Negating b,k swaps partners.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from random import Random

from mixed_bases import Equations, square


def swap(key):
    a, b, k = key
    return a, -b, -k


def coefficients(b):
    return (1, -1) if b == 0 else (0, 1 if b > 0 else -1)


def tags(m):
    p = 4*m+1
    while any(p % j == 0 for j in range(2, isqrt(p)+1)):
        p += 1
    P = 3
    while P <= 4*p:
        P *= 3
    N = 1 << (4*m+4).bit_length()
    return N, P, [(m+i, 1+i*i % p, 1) for i in range(1, m+1)]


class Diagram:
    def __init__(self, model):
        self.model = model
        self.m = model.m+3
        self.N, self.P, self.D = tags(self.m)
        self.B = (self.P-1)//2
        self.D2 = list(map(swap, self.D))
        self.marked = self.D+self.D2

    def labels(self):
        for a in range(self.N):
            for b in range(self.B+1):
                for k in ((1,) if b == 0 else coefficients(b)):
                    yield a, b, k
                    yield a, -b, -k

    def center(self, b):
        return (b+self.B) % self.P-self.B

    def table(self, plus, minus, modulus=None):
        return TwinTable(self, plus, minus, modulus)

    def translate(self, key, target):
        a = (target[0]-key[0]) % self.N
        b = self.center(target[1]-key[1])
        for k in coefficients(b):
            yield a, b, k


class TwinTable:
    def __init__(self, diagram, plus, minus, modulus=None):
        self.modulus = modulus
        self.diagram = diagram
        self.cols = defaultdict(dict)
        if any(self.reduce(x*y) for x in plus for y in minus):
            raise ValueError("The two lists must annihilate each other")
        for vals, D in ((plus, diagram.D), (minus, diagram.D2)):
            T = diagram.model.evaluate(vals)
            m = diagram.model.m
            T[m, m+1] = T[m, m+2] = 1
            if any(self.reduce(x) for x in square(T).values()):
                raise ValueError("Nonzero square")
            for (i, j), x in T.items():
                if x != 0:
                    self.cols[D[j]][D[i]] = x

    def reduce(self, x):
        return x % self.modulus if self.modulus else x

    def column(self, key, inverse=False):
        yield key, 1
        for u, c in self.cols.get(key, {}).items():
            yield u, -c if inverse else c

    def resolve(self, a, b, k):
        """Resolve signed powers directly, including a possible carry in u."""
        r = self.diagram.center(b)
        k = (k+(b-r)//self.diagram.P+1) % 3-1
        parity, i = divmod(a, self.diagram.N)
        sign = (-1)**parity
        two = coefficients(r)
        if k in two:
            yield (i, r, k), sign
        else:
            for j in two:
                yield (i, r, j), -sign

    def product(self, i, j):
        out = defaultdict(int)
        for (a, b, k), x in self.column(i):
            for (c, d, l), y in self.column(j):
                for v, sign in self.resolve(a+c, b+d, k+l):
                    for w, z in self.column(v, inverse=True):
                        out[w] += sign*x*y*z
        return {k: self.reduce(x) for k, x in out.items() if self.reduce(x) != 0}

def check_tags(m):
    N, P, D = tags(m)
    assert 4*m*m+2*m < N*((P-1)//2-1)
    assert len(set(b for _, b, _ in D)) == m
    E = list(map(swap, D))
    for inputs, expected in (
        (combinations_with_replacement(D, 2), m*(m+1)//2),
        (product(D, E), m*m),
    ):
        out = {((a+c) % N, (b+d) % P) for (a, b, _), (c, d, _) in inputs}
        assert len(out) == expected and min(x for x, _ in out) > 2*m
    for side in (D, E):
        shifts = Counter(((a-c) % N, (b-d) % P)
                         for (a, b, _), (c, d, _) in product(D, side))
        assert shifts.pop((0, 0), 0) == (m if side == D else 0)
        assert all(count == 1 for count in shifts.values())


def check_multiplier(P):
    B = (P-1)//2
    roots = {r*s % (3*P) for s in (1, -1)
             for r in (*range(1, B+1), *range(P, P+B+1))}
    E = set(range(1, 3*P))-roots
    overlaps = [len(E & {(h+x) % (3*P) for x in E}) for h in range(1, 3*P)]
    assert max(overlaps) == 2*B-1
    assert [i+1 for i, x in enumerate(overlaps) if x == max(overlaps)] == [3*B+1, 3*B+2]
    assert [l for l in range(3*P) if gcd(l, 3*P) == 1
            and {x*l % (3*P) for x in roots} == roots] == [1, 3*P-1]


def triple(C, i, j, k):
    diff = defaultdict(int)
    for l, x in C.product(i, j).items():
        for t, y in C.product(l, k).items():
            diff[t] += x*y
    for l, x in C.product(j, k).items():
        for t, y in C.product(i, l).items():
            diff[t] -= x*y
    assert not any(C.reduce(x) for x in diff.values()), (i, j, k)

def check_tables(model, witness, rng):
    diagram = Diagram(model)
    zero, one = [0]*model.n, [1]*model.n
    A = diagram.table(zero, one)
    B = diagram.table(one, zero)
    C = diagram.table(witness, zero)
    O = diagram.table(zero, zero)
    labels = list(diagram.labels())
    assert len(labels) == 2*diagram.N*diagram.P == len(set(labels))
    assert all(swap(x) == labels[j ^ 1] for j, x in enumerate(labels))
    special = set(diagram.marked)
    # All inputs whose product with a selected column can hit a selected pair.
    probes = set(product(special, repeat=2))
    for i in special:
        for origin in set(dict(A.column(i))) | set(dict(B.column(i))):
            for target in special:
                for v in diagram.translate(origin, target):
                    probes.add((i, v))
    omega = (0, 0, 1)
    for i in special:
        probes.add(((i[0], i[1], 0), omega if i[-1] == 1 else swap(omega)))
        probes.add((i, swap(omega) if i[-1] == 1 else omega))
    for _ in range(1000):
        i, j = rng.choices(labels, k=2)
        probes.add((i, j))
    values = set(model.values(witness))
    permitted = values | {x*y for x in values for y in values}
    for i, j in probes:
        a, b, c, o = (T.product(i, j) for T in (A, B, C, O))
        assert {swap(k): w for k, w in A.product(swap(i), swap(j)).items()} == b
        for l in a.keys() | b.keys() | c.keys() | o.keys():
            x, y, w, z = (d.get(l, 0) for d in (a, b, c, o))
            assert abs(x) <= 2 and abs(y) <= 2
            assert z in (x, y)
            if z == y:
                assert w == z
            else:
                assert x == z and any(w == x+v*(y-x) for v in permitted)
    for i in sorted(special):
        for sign in (1, -1):
            triple(C, i, (0, 0, sign), (0, 0, -sign))
        for _ in range(50):
            triple(C, i, rng.choice(labels), rng.choice(diagram.marked))
    print(f"Rank {len(labels)}, {len(special)} marked positions, {len(probes)} pair tests,"
          f" {len(special)*52} associativities")

    missing = {(i[0], (i[1]+i[2]*diagram.P) % (3*diagram.P)) for i in C.cols}
    for r in range(1, diagram.N, 2):
        if {(a*r % diagram.N, b) for a, b in missing} == missing:
            assert r == 1


def check_characteristics():
    diagram = Diagram(Equations(1).build())
    for p in (2, 3):
        C = diagram.table([1], [0], p)
        pure = (1, 1, 0)
        changed = diagram.D[-1]
        counts = [sum(len(C.product(i, v)) == 1 for i in diagram.labels())
                  for v in (pure, changed)]
        assert counts[0] >= diagram.N*(diagram.B-1)
        assert counts[1] <= 4*diagram.m**2+2*diagram.m
        print(f"F{p}, products of support one for tu and a changed column: {counts}")
    # 2 is a nonzero square-zero element modulo 4. Both lists can vary.
    fixed = diagram.table([2], [2], 4)
    origin = diagram.table([0], [0], 4)
    omegas = [(0, 0, 1), (0, 0, -1)]
    S = diagram.marked+omegas
    seen = False
    for i, j in product(S, repeat=2):
        v = fixed.product(i, j)
        seen |= v != origin.product(i, j)
        assert {swap(k): x for k, x in v.items()} == fixed.product(swap(i), swap(j))
        for k in omegas:
            triple(fixed, i, j, k)
    assert seen
    print("Distinct fixed variation (2,2) over Z/4, both sides nonzero")


def check_quintic():
    # Descending coefficients, exhaustive trial factors over F3.
    f = [1, 0, 0, 0, -1, -1]

    def divides(g, p):
        a = f[:]
        for i in range(len(a)-len(g)+1):
            c = a[i]
            for j, b in enumerate(g):
                a[i+j] -= c*b
        return not any(x % p for x in a)
    assert divides([1, 1, 1], 2) and divides([1, 1, 0, 1], 2)
    for r in (1, 2):
        for tail in product(range(3), repeat=r):
            assert not divides([1, *tail], 3)
    print("Quintic has distinct factors of degrees 2,3 modulo two and is irreducible modulo three")

if __name__ == "__main__":
    assert __debug__
    for size in range(3, 121):
        check_tags(size)
    print("Signed sums and all cross translations for sizes 3 through 120")
    for P in (9, 27, 81, 243, 729):
        check_multiplier(P)
    print("Only +1 and -1 preserve the layer in all five tests")
    random = Random(127)
    check_tables(Equations(1).build(), [3], random)
    eq = Equations(3)
    eq.require({(0, 1): 1, (2,): -1})
    check_tables(eq.build(), [-2, 3, -6], random)
    check_characteristics()
    check_quintic()
    print("All checks passed")
