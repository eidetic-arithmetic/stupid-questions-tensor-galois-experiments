"""Integer checks for Two Isolated Vertices. Run on Python 3.10+, assertions enabled.

Every circuit test multiplies ordered simplex monomials. We also test every
off-target witness product by solving the vertex potential equations on the
actual union, and test all complementary supports at each control square.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def sign(n):
    return -1 if n % 2 else 1


def determinant(M):
    return sum(sign(sum(i > j for i,j in combinations(p,2)))
               * product_of(M[r][s] for r,s in enumerate(p))
               for p in permutations(range(len(M))))


def product_of(values):
    n = 1
    for v in values:
        n *= v
    return n


def cochain(S, v):
    S = frozenset(S)
    assert v in S
    return S, frozenset([v])


class Graph:
    def __init__(self):
        self.edges = set()

    def cross(self, S, T):
        for a,b in product(S,T):
            assert a != b
            self.edges.add(tuple(sorted((a,b))))

    def adjacent(self, a, b):
        return tuple(sorted((a,b))) in self.edges

    def components(self, S):
        left = set(S)
        while left:
            P = {min(left)}
            while True:
                nxt = P | {i for i in left if any(self.adjacent(i,j) for j in P)}
                if P == nxt:
                    break
                P = nxt
            left -= P
            yield frozenset(P)

    def basis(self, S):
        # One indicator per component except the last, modulo constants.
        return [(frozenset(S), f) for f in list(self.components(S))[:-1]]

    def multiply(self, left, right):
        """Integer edge cochain on exact support. Returns simplicial signs."""
        A,X = left
        B,Y = right
        if A & B:
            return {}
        assert all((a in X) == (b in X) for a,b in self.edges if {a,b} <= A)
        assert all((a in Y) == (b in Y) for a,b in self.edges if {a,b} <= B)
        V = sorted(A | B)
        out = Counter()
        for x,y in product(X,Y):
            if not self.adjacent(x,y):
                continue
            # E_A(x), E_B(y) relative to ordered disk words.
            parity = sorted(A).index(x) + sorted(B).index(y)
            # Only inversions of two odd sphere letters matter.
            parity += sum(i > j for i in A-{x} for j in B-{y})
            # Convert back from the disk word on the entire union.
            parity += V.index(x) + V.index(y)
            out[tuple(sorted((x,y)))] += sign(parity)
        return out

    def value(self, cycle, left, right):
        A = self.multiply(left, right)
        ans = 0
        for i,j in zip(cycle, cycle[1:]+cycle[:1]):
            assert self.adjacent(i,j)
            ans += sign(i > j)*A.get(tuple(sorted((i,j))),0)
        return ans

    def exact(self, left, right):
        S, T = left[0], right[0]
        if S & T:
            return True
        A = self.multiply(left,right)
        potential = {}
        for component in self.components(S | T):
            stack = [min(component)]
            potential[stack[0]] = 0
            while stack:
                u = stack.pop()
                for v in component:
                    if self.adjacent(u,v):
                        a = A.get(tuple(sorted((u,v))),0)
                        val = potential[u] + sign(u > v)*a
                        if v in potential and potential[v] != val:
                            return False
                        if v not in potential:
                            potential[v] = val
                            stack.append(v)
        return True

    def partitions(self, V, size, cycle):
        """All contributing pairs of basis vectors, even for unlisted terms."""
        for I in combinations(sorted(V), size):
            for x in self.basis(I):
                for y in self.basis(set(V)-set(I)):
                    k = self.value(cycle,x,y)
                    if k:
                        yield x,y,k


def isolated(i,j):
    g = Graph()
    L, R = (0,1), (2,3)
    g.cross(L,R)
    C = (0,2,1,3)
    V = set(range(i+j-2))
    all_terms = list(g.partitions(V,i-1,C))
    # Component indicators may be redundant after taking the differences.
    n = 0
    for a,b,t in all_terms:
        assert abs(t) == 1
        assert set(C)&a[0] in [set(L),set(R)]
        assert t == sign(i*j)*g.value(C,b,a)
        n += 1
    cuts = {(a[0],b[0]) for a,b,_ in all_terms}
    assert len(cuts) == 2*comb(i+j-6,i-3)
    return len(cuts)


def circuit(l, extra=0):
    """Two rows and columns, with the last matrix entry left unspecified."""
    g = Graph()
    assert l in (3,4) and (l == 3 or extra == 0)
    rows = [-3,-2]
    cols = [10,11]
    path = list(range(1,l+1))
    D = list(range(30,30+extra))
    P,Q,R,d,f = [1,l],[20,21],[22,23],24,25
    for x,y in zip(path,path[1:]):
        g.cross([x],[y])
    g.cross(rows,[1])
    g.cross(cols,[l])
    specified = set(product(rows,cols)) - {(rows[1],cols[1])}
    for a,b in specified:
        g.cross([a],[b])
    for E,F in [(P,Q),(R,Q),(R,[d]),(P,[d]),(Q,[f])]:
        g.cross(E,F)
    V = rows+cols+path+D+Q+R+[d,f]
    assert not any(all(g.adjacent(a,b) for a,b in combinations(C,2))
                   for C in combinations(V,3))
    # Entries are ordered by support and distinguished vertex. In the
    # mixed case the degrees alternate between the row and column blocks.
    def row(a):
        if l == 3:
            return [cochain([a,2],a),cochain([a,3],a),
                    cochain([a,2,3]+D,a),cochain([a,1,3]+D,3)]
        return [cochain([a,1,3],3),cochain([a,2,4],2),
                cochain([a,2,4],4),cochain([a,3,4],a)]

    def col(b):
        if l == 3:
            return [cochain([1,3,b]+D,1),cochain([1,2,b]+D,b),
                    cochain([1,b],b),cochain([2,b],b)]
        return [cochain([2,4,b],2),cochain([1,3,b],1),
                cochain([1,3,b],3),cochain([1,2,b],b)]

    U = cochain(Q+[d]+D,20)
    W = cochain(R+([f] if l == 4 else []),22)
    def degree(u):
        return len(u[0])+1

    def square(X,Y):
        return [X[0],Y[0],X[1],Y[1]]

    guard_support = U[0] | W[0]
    anchor = square(R,Q)
    val = g.value(anchor,W,U)
    assert abs(val) == 1
    for c,e,k in g.partitions(guard_support,len(W[0]),anchor):
        assert c[0] == W[0] or (l == 4 and c[0] == U[0])
        assert abs(k) == 1
    killed = set()
    for E in ([[]] if l == 3 else [[v] for v in [2,3]+rows+cols]):
        S = frozenset(P+E)
        killed.add(S)
        V0 = S | U[0]
        count = 0
        for c,e,k in g.partitions(V0,len(S),square(P,Q)):
            assert c[0] == S or (l == 4 and c[0] == U[0])
            count += 1
            assert abs(k) == 1
        assert count
    products_checked = 0
    M0 = None
    for a,b in sorted(specified):
        C = [a]+path+[b]
        V0 = C+D
        unlisted = 0
        admissible = {(c[0],e[0]) for c,e in product(row(a),col(b))}
        admissible |= {(j,i) for i,j in admissible}
        for c,e,k in g.partitions(V0,l-1,C):
            if (c[0],e[0]) not in admissible:
                assert c[0] in killed or e[0] in killed
                unlisted += 1
        assert unlisted
        M = [[(g.value(C,e,c) if l == 3 and degree(e) == 3 else g.value(C,c,e))
              if degree(c)+degree(e) == len(V0)+2 else 0
              for e in col(b)] for c in row(a)]
        assert abs(determinant(M)) == 1
        if M0 is not None:
            assert M == M0
        M0 = M
    # Check for unintended products anywhere on this graph, including
    # the unspecified entry, same-side terms and the two extra classes.
    hv = [s for a in rows for s in row(a)] + [s for b in cols for s in col(b)]
    targets = {frozenset([a,b]+path+D) for a,b in specified}
    for x,y in combinations(hv+[U,W],2):
        if degree(x)+degree(y) != l+4+extra:
            continue
        if (x[0]|y[0]) not in targets | {guard_support}:
            assert g.exact(x,y)
            products_checked += 1
    return M0, products_checked


def three_colors(n):
    """All input graphs on n vertices. Eliminate each independent auxiliary
    and its leaf by existential quantification in the binary plane.
    """
    pts = list(product(range(2),repeat=2))

    def det(x,y):
        return (x[0]*y[1]-x[1]*y[0]) % 2

    palette = [x for x in pts if any(det(x,y) for y in pts)]
    assert len(palette) == 3
    link = {p for p in product(palette,repeat=2)
            if any(not det(p[0],w) and det(w,p[1]) for w in pts)}
    assert link == {(x,y) for x,y in product(palette,repeat=2) if x != y}
    edges = list(combinations(range(n),2))
    ok = 0
    for mask in range(1 << len(edges)):
        adj = [edge for j,edge in enumerate(edges) if mask >> j & 1]
        solution = any(all((P[i],P[j]) in link for i,j in adj)
                       for P in product(palette,repeat=n))
        ok += solution
    return ok, (1 << len(edges))-ok


def pinned(m):
    """Check the two incidence operations for every residue pair and output."""
    for x,y,z in product(range(m), repeat=3):
        assert [c for c in range(m) if (x+c)%m == 0] == [(-x)%m]
        sums = [c for c in range(m) if (-y+c)%m == (x-z+c)%m == 0]
        products = [c for c in range(m) if (c-x)%m == (y*c-z)%m == 0]
        assert sums == ([y] if (x+y-z)%m == 0 else [])
        assert products == ([x] if (x*y-z)%m == 0 else [])
    return m**3


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    print('Binary gadget on all labeled 5-vertex graphs: possible, impossible')
    print(three_colors(5))
    print('Pinned incidence triples over residues modulo 2..18:', sum(map(pinned,range(2,19))))
    print('Numbers of directed square cuts for j=3..8, rows indexed by i=3..8')
    for i0 in range(3,9):
        print([isolated(i0,j0) for j0 in range(3,9)])
    for l0, extra0 in [(3,0),(3,1),(3,4),(4,0)]:
        matrix, checks = circuit(l0,extra0)
        print('Cycle', l0+2, 'extra isolates',extra0,'off-target pairs checked',checks)
        for line in matrix:
            print(*('%2d' % x for x in line))
        print('determinant',determinant(matrix))
