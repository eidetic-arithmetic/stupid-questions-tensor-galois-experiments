"""Exact controls for Two-Ways.tex. Python 3.10+, no packages.

Use check_massey.Ring for multiplication/differentiation in the full
ordered vertex model, retaining repeated roles and all off-list supports.
"""
from collections import defaultdict
from itertools import combinations, product

from check_massey import Ring, add, scale, signed


class Four(Ring):
    def __init__(self, d):
        super().__init__(4, 1, 1)
        self.d0 = d
        self.inputs = [d]*4 if d else [6, 4, 4, 5]
        self.edges = {(0, 0), (0, 1), (1, 1)}
        self.pairs = [(0, 1), (2, 3)]
        counts = (2, d-5, d-4, 3, 1, d-2, 2, d-3) if d else (2, 1, 1, 2, 1, 2, 3, 1)
        self.slots = [-1]*4
        self.group = []
        for k, count in enumerate(counts):
            self.group.append(list(range(len(self.slots), len(self.slots)+count)))
            self.slots += [k]*count
        self.r = self.group[0]
        self.N = len(self.slots)
        self.w = [1]*self.N
        self.X = sum(self.group[::2], [])
        self.Y = sum(self.group[1::2], [])
        self.marks = ([self.group[2][-1], self.group[6][-1]] if d
                      else self.group[6][-2:])
        self.old = sorted(set(range(4, self.N))-{self.r[1]})
        self.all_cuts = self.cuts()

    def edge(self, a, b):
        if a == b:
            return False
        a, b = sorted([a, b])
        if a < 4:
            if b < 4:
                return False
            return b not in self.r or (self.r.index(b), a//2) in self.edges
        if (a in self.X) == (b in self.X):
            return True
        x, y = (a, b) if a in self.X else (b, a)
        return x not in self.marks and (self.slots[x] > self.slots[y]
                                        or (x in self.r and y in self.group[7]))

    def cuts(self):
        # Enumerate all choices of the P side, checking connectivity
        # directly by the two cliques. Neither mark is treated specially.
        ans = []
        all_set = set(self.old)
        X, Y = set(self.X), set(self.Y)
        def disconnected(J):
            V, W = J & X, J & Y
            return V and W and not any(self.edge(x, y) for x in V for y in W)
        degs = [sum(self.inputs[:2])-1, sum(self.inputs[2:])-1]
        for side, with_pair in product(range(2), repeat=2):
            k = degs[side]-1-3*with_pair
            for rest in combinations(self.old[1:], k-1):
                P = set(rest) | {self.r[0]}
                Q = all_set-P
                if not disconnected(P) or not disconnected(Q):
                    continue
                assert not with_pair
                assert len(Q)+4 == degs[1-side]
                ans.append((side, P, Q))
        assert len(ans) == (4 if self.d0 else 3)
        return ans

    def reference(self, M):
        A = {}
        for i, j in combinations(range(5), 2):
            if (i, j) == (0, 4):
                continue
            entries = []
            for (row, col), weight in (M.items() if i == 0 else [((0, 0), 1)]):
                J = sum(self.group[2*i:2*j], [])
                if not i:
                    J.remove(self.r[1-row])
                term = add(*(self.basis(J, x) for x in self.group[2*i] if x in J))
                if not i:
                    pair = self.pairs[col]
                    term = self.bar_product(self.basis(pair, pair[0]), term)
                entries.append(scale(weight*signed(j-i-1), term))
            A[i, j] = add(*entries)
        return A

    def factors(self, index, row, col):
        side, P, Q = self.all_cuts[index]
        P = P-{self.r[0]} | {self.r[row]}
        a = add(*(self.basis(P, x) for x in P if x in self.X))
        b = add(*(self.basis(Q, y) for y in Q if y in self.Y))
        pair = self.pairs[col]
        b = self.bar_product(self.basis(pair, pair[0]), b)
        assert not self.d(a) and not self.d(b)
        return side, a, b

    def check(self, A):
        for (i, j), v in A.items():
            assert all(self.degree(w) == sum(self.inputs[i:j])-(j-i-1) for w in v)
            assert self.d(v) == self.rhs(A, i, j)
        value = self.rhs(A, 0, 4)
        assert not self.d(value)
        return value

    def eval_cycle(self, value, row, col):
        assert (row, col) in self.edges
        pair = self.pairs[col]
        r = self.r[row]
        J = set(self.old)-{self.r[0]} | {r} | set(pair)
        path = [r, self.group[7][0], self.group[1][0], self.group[6][0], r]
        ans = 0
        for a, b in zip(path, path[1:]):
            for s, z in zip([1, -1], pair):
                (w, c), = self.basis(J, z, a, b).items()
                ans += s*c*signed(a > b)*value.get(w, 0)
        return ans

    def fill(self, value):
        # The corner is a sum of triangles supported at the first apex
        # of a column pair. Integrate along every edge of its link.
        by_support = defaultdict(dict)
        for w, c in value.items():
            J = tuple(v for v, x in enumerate(w) if x)
            z, a, b = [v for v in J if w[v] == 2]
            assert z in (0, 2) and len(set(J) & set(self.r)) == 1
            by_support[J, z][a, b] = c*self.basis(J, z, a, b)[w]
        assert len(by_support) == 3  # The missing entry vanishes as a cochain.
        assert all(not ({0, 1, self.r[1]} <= set(J)) for J, _ in by_support)
        pieces = []
        for (J, z), values in by_support.items():
            nodes = {a for a in J if self.edge(a, z)}
            pot = {}
            for a in sorted(nodes):
                if a in pot:
                    continue
                pot[a] = 0
                stack = [a]
                while stack:
                    u = stack.pop()
                    for v in nodes:
                        if not self.edge(u, v):
                            continue
                        q = pot[u]-signed(u > v)*values.get(tuple(sorted((u, v))), 0)
                        if v in pot:
                            assert pot[v] == q
                        else:
                            pot[v] = q
                            stack.append(v)
            pieces.extend(scale(c, self.basis(J, z, a)) for a, c in pot.items())
        result = add(*pieces)
        assert self.d(result) == value
        return len(result)


def exercise(d):
    K = Four(d)
    h = len(K.all_cuts)
    base = K.check(K.reference({ij: 1 for ij in K.edges}))
    sign = K.eval_cycle(base, 0, 0)
    assert abs(sign) == 1
    corrections = []
    for k in range(h):
        signs = set()
        for i, j in K.edges:
            side, a, b = K.factors(k, i, j)
            v = K.bar_product(b, a) if side else K.bar_product(a, b)
            signs.add(-sign*K.eval_cycle(v, i, j))
        assert len(signs) == 1 and abs(next(iter(signs))) == 1
        corrections.append(signs.pop())
    p = [[1+k+i*(k+1) for k in range(h)] for i in range(2)]
    q = [[k+2+3*j for k in range(h)] for j in range(2)]
    M = {(i, j): sum(x*y for x, y in zip(p[i], q[j])) for i, j in K.edges}
    A = K.reference(M)
    assert all(K.eval_cycle(K.check(A), i, j) == sign*M[i, j] for i, j in K.edges)
    keys = [(0, 2), (2, 4)]
    for k in range(h):
        for i in range(2):
            s, a, b = K.factors(k, i, i)
            A[keys[s]] = add(A[keys[s]], scale(p[i][k], a))
            A[keys[1-s]] = add(A[keys[1-s]], scale(q[i][k]*corrections[k], b))
    value = K.check(A)
    assert all(K.eval_cycle(value, i, j) == 0 for i, j in K.edges)
    filled = K.fill(value)
    print(K.inputs, "ordered cuts", h, "signs", corrections,
          "corner triangles", len(value), "primitive terms", filled)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for degree in [0, 6, 7]:
        exercise(degree)

