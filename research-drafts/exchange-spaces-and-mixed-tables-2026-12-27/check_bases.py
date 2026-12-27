"""Check Two-Bases.tex directly, using only the standard library."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod

from mixed_bases import Equations, Free, Table, exponents, square


def sidon(m):
    D, N = exponents(m)
    sums = {a+b for a, b in combinations_with_replacement(D, 2)}
    differences = {(a-b) % N for a in D for b in D if a != b}
    assert len(sums) == m*(m+1)//2 and len(differences) == m*(m-1)
    assert min(sums) > max(D) and max(sums) < N
    assert min(D) >= 3 and 1 not in differences


def check_template(model):
    # The column condition, on the support before setting any variables.
    cols = [{i} for i in range(model.m)]
    varied = {}
    for (i, j), c in model.template.items():
        cols[j].add(i)
        if isinstance(c, Free):
            assert j not in varied
            varied[j] = i
    for j, k in combinations(varied, 2):
        if varied[j] == varied[k]:
            assert len(cols[j] & cols[k]) == 1


def independent_square(T):
    # Reconstruct every potentially nonzero equation by direct multiplication.
    n = max(max(key) for key in T)+1
    return {(i, k): x for i in range(n) for k in range(n)
            if (x := sum(T.get((i, j), 0)*T.get((j, k), 0) for j in range(n)))}


def enumerate_matrix():
    eq = Equations(3)
    eq.require({(0, 1): 1, (2,): -1})
    model = eq.build()
    check_template(model)
    print(f"Equation xy=z, dimension {model.m} for H, cyclotomic rank {model.N}")
    # Each free position gets its own bit, including the ones that have to agree.
    free = [key for key, c in model.template.items() if isinstance(c, Free)]
    expected = {tuple(model.evaluate((x, y, x*y))[key] for key in free)
                for x, y in product(range(2), repeat=2)}
    got = [set() for _ in range(3)]
    for bits in product(range(2), repeat=len(free)):
        T = dict(model.template)
        T.update(zip(free, bits))
        err = square(T)
        for bucket, p in zip(got, (0, 2, 3)):
            if all(p and x % p == 0 for x in err.values()):
                bucket.add(bits)
    assert all(bucket == expected for bucket in got)
    print(f"  {2**len(free)} independent bit patterns, exactly four solutions over Z, F2, F3")
    case = (2, 3, 6)
    C = model.table(case)
    for z, (i, j, k) in zip(case, model.readouts):
        assert C.product(i, j)[k] == z
    i, j, k = model.readouts[-1]
    print(f"  at {case} coefficient ({i},{j},{k}) reads {C.product(i, j)[k]}")
    for x, y, z in product(range(-2, 3), repeat=3):
        T = model.evaluate((x, y, z))
        assert independent_square(T) == square(T)
        assert bool(square(T)) == (x*y != z)
    return model


def check_products(model, tests):
    A, B = model.parents()
    # Arc positions where a shifted changed power hits another changed power.
    probes = {(i, j) for i in model.D for j in model.D}
    for i in model.D:
        for a in A.basis(i).keys() | B.basis(i).keys():
            for b in model.D:
                probes.add((i, (b-a) % model.N))
    probes.update((i-1, 1) for i in model.D)
    probes.update((i, 1) for i in model.D)
    parent_rows = {(i, j): (A.product(i, j), B.product(i, j)) for i, j in probes}
    for z in tests:
        C = model.table(z)
        vals = set(model.values(z))
        allowed = vals | {x*y for x in vals for y in vals}
        for (i, j), (a, b) in parent_rows.items():
            c = C.product(i, j)
            for k in a.keys() | b.keys() | c.keys():
                x, y, w = a.get(k, 0), b.get(k, 0), c.get(k, 0)
                assert abs(x) <= 2 and abs(y) <= 2
                if x == y:
                    assert x == w
                else:
                    assert Fraction(w-x, y-x) in allowed
    print(f"  {len(probes)} pairs including every changed-column overlap, {len(tests)} solutions")


def associativity(table):
    # Original ordered triples, with no commutativity assumed in the test.
    n = table.N
    rows = [[table.product(i, j) for j in range(n)] for i in range(n)]
    for i, j, k in product(range(n), repeat=3):
        diff = defaultdict(int)
        for l, a in rows[i][j].items():
            for t, b in rows[l][k].items():
                diff[t] += a*b
        for l, a in rows[j][k].items():
            for t, b in rows[i][l].items():
                diff[t] -= a*b
        assert not any(diff.values()), (i, j, k)
    return rows


def little_pair(n, D, endpoints, solutions):
    def make(values):
        T = {(i, i+1): x for i, x in enumerate(values)}
        return associativity(Table(n, D, T))

    A, B = map(make, endpoints)
    for z in solutions:
        C = make(z)
        for i, j in product(range(n), repeat=2):
            a, b, c = A[i][j], B[i][j], C[i][j]
            for k in a.keys() | b.keys() | c.keys():
                x, y, w = a.get(k, 0), b.get(k, 0), c.get(k, 0)
                assert x != y or x == w
                if all(0 <= v <= 1 for v in z):
                    assert min(x, y) <= w <= max(x, y)
                if set(z) <= {0, 1}:
                    assert w in (x, y)
    print(f"Rank {n}, D={D}, {len(solutions)+2} tables, every triple and every common coefficient")


def balanced():
    eq = Equations(4)
    polynomial = {(0, 1, 2): 1, (3,): -1, (1,): 2, (0,): -2}
    eq.require(polynomial)
    model = eq.build()
    check_template(model)
    good = []
    for z in product(range(-2, 3), repeat=4):
        err = sum(coeff*prod(z[i] for i in term) for term, coeff in polynomial.items())
        assert bool(err) == bool(square(model.evaluate(z)))
        if not err:
            good.append(z)
    print(f"Repeated terms and a cubic, {len(good)} solutions in [-2,2]^4")
    check_products(model, good[::max(1, len(good)//7)])

def test_faces(size, nf, d):
    from mixed_bases import Polyhedron

    box = Polyhedron(size, nf, d)
    model = box.model
    check_template(model)
    A, B = model.parents()

    def vertex(i):
        return [int(j == i) for j in range(size)]

    assert box.table(vertex(0)).columns == A.columns
    assert box.table(vertex(1)).columns == B.columns

    def possible(J):
        return not any(set(f) <= set(J) for f in nf)

    supported = 0
    for k in range(1, size+1):
        for J in combinations(range(size), k):
            x = tuple(Fraction(int(i in J), k) for i in range(size))
            lift = box.lift(x)
            assert all(0 <= u <= 1 for u in model.values(lift))
            good = not square(model.evaluate(lift))
            assert good == possible(J)
            supported += good

    def affine_degree(values):
        degree = 0
        while any(values):
            degree += 1
            values = [y-x for x, y in zip(values, values[1:])]
        return max(0, degree-1)

    degree, edges = 2**d, 0
    for i, j in combinations(range(size), 2):
        if not possible((i, j)):
            continue
        edges += 1
        # Interpolate all variables on this edge and test the recorded square
        # of one variable of maximum degree. Work over Q, with exact samples.
        lifts = []
        for k in range(degree+3):
            t = Fraction(k, degree+2)
            x = [0]*size
            x[i], x[j] = 1-t, t
            lifts.append(box.lift(x))
        vs = [model.values(lift) for lift in lifts]
        top, index = max((affine_degree(list(seq)), ell)
                         for ell, seq in enumerate(zip(*vs)))
        assert top == degree//2
        a, b = next(key for key, entry in model.template.items() if entry == Free(index))
        values = [model.table(lift).product(model.D[b], model.D[b]).get(2*model.D[a], 0)
                  for lift in lifts]
        assert values == [v[index]**2 for v in vs]
        assert affine_degree(values) == degree
    print(f"Box on {size} vertices, {supported} nonempty faces, {edges} edges of degree {degree}")


if __name__ == "__main__":
    assert __debug__
    for m in range(1, 201):
        sidon(m)
    print("All sum, difference and separation tests for sizes 1 through 200")
    little_pair(16, (3, 5), [(0,), (1,)], [(2,), (-1,), (Fraction(1, 2),)])
    little_pair(32, (7, 9, 13), [(0, 1), (1, 0)],
                [(0, 0), (2, 0), (0, -1), (0, Fraction(2, 3))])
    example = enumerate_matrix()
    check_products(example, [(0, 0, 0), (2, 3, 6), (-2, 1, -2),
                             (Fraction(1, 2), 3, Fraction(3, 2))])
    balanced()
    # First the figure in the paper, then a nonflag complex. The latter
    # includes higher nonfaces through either parent and through neither.
    edges = {(0, 2), (0, 3), (2, 3), (3, 4), (3, 5), (1, 4), (1, 5)}
    test_faces(6, set(combinations(range(6), 2))-edges, 2)
    nonfaces = [(0, 1), (0, 2, 3), (1, 4, 5), (2, 3, 4, 5)]
    test_faces(6, nonfaces, 2)
    test_faces(6, nonfaces, 3)
    test_faces(3, [(0, 1)], 5)
    print("All checks passed")
