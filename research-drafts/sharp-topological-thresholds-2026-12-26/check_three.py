"""Three.tex. Expand every vertex and compute in ordered squarefree words."""
from itertools import combinations, product
from math import comb
from check_massey import Ring, add, scale, signed


class Three(Ring):
    def __init__(self, G, sizes):
        super().__init__(4, 1, 1)
        self.sizes, self.G = sizes, G
        u, v, w, y = sizes
        assert min(sizes) >= 2 and v <= w
        self.N = 0

        def block(n):
            self.N += n
            return list(range(self.N-n, self.N))

        self.a, self.b = block(1), block(u-1)
        self.r = [block(v-1) for _ in range(2)]
        self.c = [block(1) for _ in range(2)]
        self.s = [block(v-1) for _ in range(2)]
        self.g, self.h, self.z = block(w-v+1), block(y-1), block(1)
        self.U = block(w)
        self.V, self.W, self.L, self.F, self.D, self.B = [block(v) for _ in range(6)]
        self.free = self.b+self.g+self.h
        self.marks = list(combinations(self.free, u-1))
        self.w = [1]*self.N
        self.edges = set()

        def join(P, Q):
            self.edges.update(tuple(sorted((x, y))) for x in P for y in Q if x != y)

        R, C, S = [sum(t, []) for t in [self.r, self.c, self.s]]
        join(self.a, R+self.z)
        join(C, self.z+self.b)
        join(self.h, S+self.g)
        join(self.g, self.z)
        for j in range(2):
            join(self.s[j], self.c[j])
        for i, j in G:
            join(self.r[i], self.s[j])
        join(self.U, R+self.b+self.z)
        join(self.V, S+self.z+self.D+self.B)
        join(self.D, R)
        join(self.B, self.b)
        join(self.W, R+C+self.L+self.F)
        join(self.L, self.b+self.g)
        join(self.F, self.h+self.z)
        assert all(not any(self.edge(x, t) and self.edge(y, t) for t in range(self.N))
                   for x, y in self.edges)

    def edge(self, x, y):
        return tuple(sorted([x, y])) in self.edges

    def support(self, i, j):
        return self.a+self.b+self.r[i]+self.c[j]+self.s[j]+self.g+self.h+self.z

    def E(self, J, X):
        return add(*(self.basis(J, x) for x in X))

    def ref(self, M):
        E = self.E
        u, v, w, y = self.sizes
        a, b, g, h, z = self.a, self.b, self.g, self.h, self.z
        V = self.V
        P = [self.D, self.B, V]
        A = {(0, 1): E(a+b, a),
             (1, 2): add(*(E(t, t[:1]) for t in P+[self.W, self.L, self.F]),
                         *(E(s+z, s) for s in self.s)),
             (2, 3): add(E(self.U, self.U[:1]), *(E(s+g, s) for s in self.s)),
             (3, 4): E(h+z, h),
             (0, 2): {},
             (1, 3): add(*(scale(-signed(v*w), E(V+s+g, V[:1])) for s in self.s)),
             (2, 4): add(*(scale(-1, E(s+g+h+z, s)) for s in self.s),
                         *(scale(-signed((1+v)*(w+y-v)+v*(p == V)), E(p+g+h, p[:1]))
                           for p in P)),
             (0, 3): {}, (1, 4): {}}
        for (i, j), m in M.items():
            r, c, s = self.r[i], self.c[j], self.s[j]
            J = r+c+s+g
            for key, val in [((1, 2), E(r+c, c)),
                             ((1, 3), E(J, r+s)),
                             ((0, 3), scale(-1, E(a+b+J, a))),
                             ((1, 4), scale(-1, E(J+h+z, r+s)))]:
                A[key] = add(A[key], scale(m, val))
        return A

    def check(self, A):
        for (i, j), val in A.items():
            assert all(self.degree(p) == sum(self.sizes[i:j])+1 for p in val)
            err = add(self.rhs(A, i, j), scale(-1, self.d(val)))
            assert not err, (i, j, err)
        result = self.rhs(A, 0, 4)
        assert not self.d(result)
        return result

    def cuts(self, i, j, x):
        P = self.a+self.c[j]+self.s[j]+list(x)
        Q = self.r[i]+self.z+[y for y in self.free if y not in x]
        return P, Q

    def attain(self, M, p, q):
        A = self.ref(M)
        u, v, w, y = self.sizes
        for i, j, k in product(range(2), range(2), range(len(self.marks))):
            P, Q = self.cuts(i, j, self.marks[k])
            J = self.support(i, j)
            sign = self.bar_product(self.E(P, self.a), self.E(Q, self.r[i]))
            key, c = next(iter(sign.items()))
            sign = c*self.basis(J, self.a[0], self.r[i][0])[key]
            if i == 0:
                A[0, 2] = add(A[0, 2], scale(sign*q[j][k], self.E(P, self.a)))
            if j == 0:
                z = p[i][k]
                A[2, 4] = add(A[2, 4], scale(z, self.E(Q, self.r[i])))
                for T in [self.W, self.D]:
                    A[1, 4] = add(A[1, 4], scale(-signed(v*(w+y))*z, self.E(T+Q, T[:1])))
        return self.check(A)

    def partitions(self, i, j):
        J = self.support(i, j)
        a, b, g, h, z = self.a, self.b, self.g, self.h, self.z
        r, c, s = self.r[i], self.c[j], self.s[j]
        route = [a[0], r[0], s[0], c[0], z[0], a[0]]

        def components(vertices, extra):
            S = set(vertices)
            while S:
                T = {min(S)}
                while True:
                    more = {y for y in S-T if any(
                        self.edge(x, y) or {x, y} in extra for x in T)}
                    if not more:
                        break
                    T |= more
                S -= T
                if S:
                    yield T

        keep = set()
        for P in combinations(J, sum(self.sizes[:2])):
            Q = set(J)-set(P)
            first = list(components(P, [{x, t} for x in r for t in b+z]))
            if not first:
                continue
            extra = []
            if set(b+g+h+z) & Q:
                extra.extend({x, v} for x in r for v in c)
            if set(b+r) & Q:
                extra.extend({x, t} for x in s for t in z)
            second = list(components(Q, extra))
            for u, v in product(first, second):
                n = sum((x in u and y in v)-(x in v and y in u)
                        for x, y in zip(route, route[1:]))
                if n:
                    assert abs(n) == 1
                    keep.add(P)
        assert keep == {tuple(sorted(self.cuts(i, j, x)[0])) for x in self.marks}, keep

    def squares(self, i, j):
        A = self.ref({ij: 1 for ij in self.G})

        def hits(k, S, T):
            square = {S[0], S[-1], T[0], T[-1]}
            assert all(self.edge(x, y) for x in S for y in T)
            assert not self.edge(S[0], S[-1]) and not self.edge(T[0], T[-1])
            keys = {tuple(v for v, d in enumerate(w) if d) for w in A[k, k+1]}
            return {j for j in keys if len(square & set(j)) >= 2}

        r, c, s = self.r[i], self.c[j], self.s[j]
        for x, y in product(r, self.b+self.z):
            assert not hits(0, self.U, [x, y])
            assert hits(2, self.U, [x, y]) == {tuple(self.U)}
        for T, P in [(self.W, r+c), (self.V, s+self.z),
                     (self.W, self.L), (self.W, self.F), (self.V, self.D), (self.V, self.B)]:
            assert not hits(3, T, P)
            assert hits(1, T, P) == {tuple(T), tuple(P)}


def run(sizes, full=True):
    u, v, w, y = sizes
    grid = list(product(range(2), repeat=2))
    n = comb(u+w-v+y-1, u-1)
    p = [[1+(-1)**x*(a+2*x) for x in range(n)] for a in range(2)]
    q = [[3+(-1)**(x//2)*(x+3*b) for x in range(n)] for b in range(2)]
    for bits in (product([0, 1], repeat=4) if full else [(1, 1, 0, 1)]):
        G = {key for key, bit in zip(grid, bits) if bit}
        K = Three(G, sizes)
        T = {(i, j): sum(x*y for x, y in zip(p[i], q[j])) for i, j in grid}
        M = {ij: T[ij] for ij in G}

        def term(i, j, n):
            return scale(n, add(*(K.basis(K.support(i, j), K.a[0], x) for x in K.r[i])))

        assert K.check(K.ref(M)) == add(*(term(i, j, -M[i, j]) for i, j in G))
        delta = K.attain(M, p, q)
        assert delta == add(*(term(i, j, T[i, j]) for i, j in grid if (i, j) not in G))
        assert delta == K.d(add(*(scale(T[i, j], K.E(K.support(i, j), K.r[i]))
                                 for i, j in grid if (i, j) not in G)))
        for i, j in G:
            K.squares(i, j)
    K.partitions(0, 0)
    print("degrees", tuple(s+1 for s in sizes), "patterns", 16 if full else 1,
          "cuts", comb(sum(sizes), u+v), "live", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for k in range(2, 5):
        run((k,)*4)
    for a, b, c, d in product([2, 3], repeat=4):
        run((a, b, c+2, d), False)
    print("reference, perturbations, squares, off-list primitives and triangle exclusions checked")
    print("all cuts enumerated on one specified support per degree list")
