"""Integer controls for One Homogeneous Polynomial and Every Enumerable Set.

Use Python 3.10+ with assertions enabled. No mathematical packages.
The surface test constructs integral capped prism cycles, not just ranks.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd

from check_massey import Ring, add, scale, signed


def parity(p):
    return signed(sum(i > j for i, j in combinations(p, 2)))


def boundary(z):
    out = Counter()
    for face, mult in z.items():
        for i in range(len(face)):
            out[face[:i] + face[i+1:]] += mult * signed(i)
    return {f: n for f, n in out.items() if n}


def prism(z, step, sign, chain):
    """Triangulated prism of a surface map, dropping degeneracies."""
    for tri, mult in z.items():
        for i in range(3):
            face = tri[:i+1] + tuple(map(step, tri[i:]))
            if len(set(face)) == 4:
                chain[face] += sign * mult * signed(i)


def torus(k):
    """A triangulated torus maps to two triangles by the two projections.
    The second graph map wraps k times. A vertex is (side, layer, face).
    Layer 0 is the face poset of the surface, layer 1 that of a target graph.
    """
    height = 3*abs(k)

    def vertex(i, j):
        return i % 3, j % height

    def graph_map(v):
        side, layer, s = v
        if layer:
            return v
        return side, 1, frozenset(
            (pt[side] * (-1 if side and k < 0 else 1)) % 3 for pt in s)

    def move(v):
        return 1, 0, v[2]

    def edge(v, w):
        """Cocycle of period +1 on a subdivided oriented 3-cycle."""
        (side, _, a), (side1, _, b) = graph_map(v), graph_map(w)
        assert side == side1 and a <= b
        return int(a == {0} and b == {0, 1})

    surf = Counter()
    for i, j in product(range(3), range(height)):
        a, b, c, d = (vertex(i+x, j+y) for x, y in ((0,0), (1,0), (1,1), (0,1)))
        for tri in [(a,b,c), (a,c,d)]:
            for pi in permutations(range(3)):
                flag = tuple((0, 0, frozenset(tri[t] for t in pi[:r]))
                             for r in (1,2,3))
                surf[flag] += parity(pi)
    assert not boundary(surf)
    other = {tuple(map(move, tri)): v for tri, v in surf.items()}
    cap = Counter()
    prism(surf, move, 1, cap)
    prism(surf, graph_map, -1, cap)
    prism(other, graph_map, 1, cap)
    assert not boundary(cap)
    # Check the two endpoint cocycles on every (possibly capped) triangle.
    for cell in cap:
        for a,b,c in combinations(cell, 3):
            if a[0] == c[0]:
                assert edge(a,b) - edge(a,c) + edge(b,c) == 0
    join = -sum(cv * edge(a,b) * edge(c,d) for (a,b,c,d), cv in cap.items()
                if b[0] == 0 and c[0] == 1)
    cup = sum(cv * edge(a,b) * edge(move(b), move(c)) for (a,b,c), cv in surf.items())
    assert join == cup == k
    return len(surf), len(cap), join


def split_test(s, h, ni, nj):
    assert ni % 2 == nj % 2 == 0
    p = 2*s-1
    r = 2*p+9
    B = (h+1)*r+8
    B += (B+1) % 2
    A = nj*B+9
    U, V = A*ni+2, B*nj+2
    T = U+V+p+1
    ring = Ring(4, 1, 1)
    ring.w = (r, T-r, p, 1, U+1, V+p, p, T-p)
    # All four positional weight sums are even. The standard representatives
    # therefore use the same exponents as in the unweighted complex.
    standard = ring.standard()
    for ij, a in standard.items():
        assert ring.d(a) == ring.rhs(standard, *ij)
    assert ring.cycle(ring.rhs(standard, 0, 4)) == -1

    def disconnected(J):
        reach = {min(J)} if J else set()
        while True:
            next_set = reach | {i for i in J if any(ring.edge(i, j) for j in reach)}
            if reach == next_set:
                return reach != J
            reach = next_set

    P = frozenset((0,1,3,5))
    Q = ring.full - P
    assert {J for mask in range(256)
            if disconnected(J := frozenset(i for i in ring.full if mask >> i & 1))
            and disconnected(ring.full - J)} == {P, Q}
    assert sum(ring.w[i] for i in P) + U == 2*T
    assert sum(ring.w[i] for i in Q) + V == 2*T
    l, q = ring.basis(P, 0), ring.basis(Q, 7)
    assert not ring.d(l) and not ring.d(q)
    sign = ring.cycle(ring.bar_product(l, q))
    assert abs(sign) == 1
    q = scale(sign, q)
    for x,y,z,w in product((-1,0,1), repeat=4):
        a = standard.copy()
        a[0,2] = add(a[0,2], scale(x,l), scale(y,q))
        a[2,4] = add(a[2,4], scale(z,l), scale(w,q))
        for ij, v in a.items():
            assert ring.d(v) == ring.rhs(a, *ij)
        assert ring.cycle(ring.rhs(a,0,4)) == -1 + x*w-y*z

    # Exhaust possible counts in the two colors and all omitted K vertices.
    for q0, ideal in [(U,(ni,0,2)), (V,(0,nj,2)), (U+V,(ni,nj,4))]:
        assert [(i,j,shift) for i,j in product(range(ni+1),range(nj+1))
                if 1 <= (shift := q0-i*A-j*B) <= 5] == [ideal]
    for k, mask in product(range(1,h+1),range(256)):
        keep = {i for i in ring.full if not mask >> i & 1}
        M = sum(ring.w[i] for i in ring.full-keep)
        shift = 6+M-k*r
        assert 6+M+B-k*r > 7
        if 1 <= shift <= 6:
            assert shift == 6 and 0 not in keep
    return T, sign


def multiply(X, Y, m):
    cols = list(zip(*Y))
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) % m for col in cols)
                 for row in X)


def chart(m):
    """All raw 3 by 2 and 2 by 3 factorizations passing the unit block."""
    rows = list(product(range(m), repeat=2))
    mat = list(product(rows, repeat=2))
    ident = ((1,0), (0,1))
    counts = Counter()
    units = 0
    for L in mat:
        if gcd(L[0][0]*L[1][1]-L[0][1]*L[1][0], m) != 1:
            continue
        (R,) = [B for B in mat if multiply(L,B,m) == ident]
        units += 1
        for x,y in product(rows, repeat=2):
            a,b,c = multiply(L+(x,), tuple(row+(u,) for row,u in zip(R,y)), m)
            if c[1] or b[2] or c[0] != a[2]:
                continue
            t = c[0]
            assert c[2] == t*t % m
            if (6*c[2] - 5*c[0] + 1) % m == 0:
                counts[t] += 1
    assert counts == {u:units for u in range(m) if (2*u-1)*(3*u-1) % m == 0}
    return sorted(counts.items())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    print('Torus winding, surface triangles, capped tetrahedra, join pairing')
    for j in [-5,-2,-1,1,2,3,6]:
        print(j, *torus(j))
    print('(s,h,|I|,|J|), T, sign of ordered generators')
    for case in [(1,1,2,2),(1,6,8,4),(2,3,60,60),(4,10,12,20),(11,50,8,10)]:
        print(case, *split_test(*case))
    print('405 pairs of independent two-component changes checked')
    print('Modulus, (guard root, number of raw factorizations)')
    for m0 in range(2,6):
        print(m0, chart(m0))
