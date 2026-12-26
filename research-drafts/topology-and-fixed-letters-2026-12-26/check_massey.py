"""Ordinary vs prescribed-support Massey products on the two-clique complex.

Use Python 3.10+ with assertions enabled. Compute directly in the tensor
algebra with cells 0 (unit), 1 (s), 2 (ds). No topology packages needed.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd


def signed(parity):
    return -1 if parity % 2 else 1


def scale(a, v):
    return {p: a*c for p, c in v.items() if a*c}


def add(*terms):
    v = Counter()
    for term in terms:
        v.update(term)
    return {p: c for p, c in v.items() if c}


class Ring:
    def __init__(self, n, a, b):
        self.n = n
        self.w = (a, b)*n
        self.W = a+b
        self.g = gcd(a, b)
        self.left, self.right = 1 + b//self.g, 1 + a//self.g
        self.N = 2*n
        self.full = frozenset(range(self.N))

    def edge(self, i, j):
        if (i+j) % 2 == 0:
            return i != j
        x, y = (i, j) if i % 2 == 0 else (j, i)
        return x > y or (x == 0 and y == self.N-1)

    def face(self, cells):
        return all(self.edge(i, j) for i, j in combinations(
            (k for k, c in enumerate(cells) if c == 2), 2))

    def deg(self, i, c):
        return self.w[i] + c - 1 if c else 0

    def degree(self, cells):
        return sum(self.deg(i, c) for i, c in enumerate(cells))

    def d(self, v):
        out = Counter()
        for p, c in v.items():
            before = 0
            for i, cell in enumerate(p):
                if cell == 1:
                    q = p[:i]+(2,)+p[i+1:]
                    if self.face(q):
                        out[q] += signed(before)*c
                before += self.deg(i, cell)
        return add(out)

    def bar_product(self, v, w):
        """(-1)^(1+|v|) times the graded tensor product."""
        out = Counter()
        for p, c in v.items():
            for q, e in w.items():
                if any(i and j for i, j in zip(p, q)):
                    continue
                t = tuple(i+j for i, j in zip(p, q))
                if not self.face(t):
                    continue
                before = 0
                exponent = 1+self.degree(p)
                for i, (r, s) in enumerate(zip(p, q)):
                    exponent += before*self.deg(i, r)
                    before += self.deg(i, s)
                out[t] += signed(exponent)*c*e
        return add(out)

    def basis(self, J, *F):
        """Normalise to the usual simplicial boundary on each support."""
        assert set(F) <= set(J)
        p = tuple(2 if i in F else int(i in J) for i in range(self.N))
        assert self.face(p)
        return {p: signed(sum(self.w[j] for i in F for j in J if j < i))}

    def rhs(self, A, i, j):
        return add(*(self.bar_product(A[i, k], A[k, j]) for k in range(i+1, j)))

    def verify(self, A):
        """Use half-open, zero-based intervals [i,j). Check every equation."""
        for (i, j), v in A.items():
            assert all(self.degree(p) == (j-i)*self.W+1 for p in v)
            assert self.d(v) == self.rhs(A, i, j)
        value = self.rhs(A, 0, self.n)
        assert not self.d(value)
        assert all(all(p) and p.count(2) == 2 for p in value)
        return value

    def standard(self):
        return {(i,j): scale(signed(j-i-1), self.basis(range(2*i,2*j), 2*i))
                for i, j in combinations(range(self.n+1), 2) if j-i < self.n}

    def cycle(self, v):
        path = (0, self.N-1, 1, self.N-2, 0)
        ans = 0
        for i, j in zip(path, path[1:]):
            (p, c), = self.basis(self.full, i, j).items()
            ans += signed(i > j)*c*v.get(p, 0)
        return ans

    def perturb(self):
        A = self.standard()
        ell, h = self.left, self.n-self.right
        assert 2 <= ell <= h <= self.n-2
        outside = [i for i in range(self.n) if not ell <= i < h]
        P = {0} | {2*i+1 for i in outside if i != self.n-1}
        Q = self.full - P - set(range(2*ell, 2*h))
        assert Q == {self.N-1} | {2*i for i in outside if i}
        signs = []
        for j in range(ell, h+1):
            B = self.basis(P | set(range(2*ell, 2*j)), 0)
            error = add(self.rhs(A, 0, j), scale(-1, self.d(A[0, j])))
            s = 1 if self.d(B) == error else -1
            assert scale(s, self.d(B)) == error
            A[0, j] = add(A[0, j], scale(s, B))
            signs.append(s)
        A[h, self.n] = add(A[h, self.n], self.basis(Q, self.N-1))
        return A, signs

    def check(self):
        ordinary = self.verify(self.standard())
        bridge = self.basis(self.full, 0, self.N-1)
        coboundary = scale(signed(self.n-1), self.d(self.basis(self.full, 0)))
        assert self.cycle(ordinary) == signed(self.n-1)
        assert ordinary == add(coboundary, scale(signed(self.n-1), bridge))
        if self.n >= self.left + self.right:
            modified, signs = self.perturb()
            new = self.verify(modified)
            change = self.cycle(new)-self.cycle(ordinary)
            assert abs(change) == 1
            assert new == add(ordinary, scale(change, bridge))
            r = -signed(self.n-1)*change
            std = self.standard()
            ij = (self.n-self.right, self.n)
            Q = add(modified[ij], scale(-1, std[ij]))
            modified[ij] = add(std[ij], scale(r, Q))
            assert self.verify(modified) == coboundary
            for target in (1, -3, 7):
                modified[ij] = add(std[ij], scale(change*(target-signed(self.n-1)), Q))
                assert self.verify(modified) == add(coboundary, scale(target, bridge))
            return r, signs
        return None

    def supports(self):
        """Independent graph search on all subsets with eligible vertex degree."""
        bad = 0
        count = 0
        for mask in range(1, 1 << self.N):
            J = {i for i in self.full if mask >> i & 1}
            m, rem = divmod(sum(self.w[i] for i in J), self.W)
            if rem or not 2 <= m < self.n:
                continue
            seen = {min(J)}
            while True:
                nxt = seen | {v for v in J if any(self.edge(v,u) for u in seen)}
                if nxt == seen:
                    break
                seen = nxt
            if seen != J:
                count += 1
                defect = sum(signed(i)*(i//2+1) for i in J)
                bad += defect >= 0
        assert bool(bad) == (self.n >= self.left+self.right)
        return count, bad


def main():
    print('n  a  b  first flexible n  standard  sign to cancel  prefix signs')
    for n, a, b in [(3,1,1), (4,1,1), (5,1,1), (6,1,1), (8,1,1),
                    (5,3,1), (6,3,1), (7,3,1), (10,3,1), (6,2,3),
                    (7,2,3), (8,2,3), (10,2,3), (9,6,4), (13,4,7)]:
        R = Ring(n,a,b)
        t = R.check()
        r, signs = t or ('-', [])
        print(f'{n:2} {a:2} {b:2} {R.left+R.right:13} {signed(n-1):10} {r:15} ', signs)
    k0 = k1 = 0
    for i, j in product(range(1,7), repeat=2):
        for n in range(3,12):
            if Ring(n,i,j).check() is None:
                k0 += 1
            else:
                k1 += 1
    print('All defining equations and the full-support identity, 1<=a,b<=6 and 3<=n<=11')
    print(k0, 'standard cases below threshold;', k1, 'also with adjusted values 0, 1, -3, 7')
    print('Disconnected supports in proper primitive degrees, and those with defect >= 0')
    for a,b in [(1,1),(3,1),(2,1),(2,3),(3,5)]:
        print(f'weights ({a},{b}), n = 3..8:', [Ring(n,a,b).supports() for n in range(3,9)])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    main()
