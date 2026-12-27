"""Integral controls for One-Circle and Sharp-Dimension. Run with Python 3.10+.

The compiler uses 0,1 for the unit rows and 2,...,n+2 for successive
rows. Its variable indices start at 1. Output triples are signed powers
(coefficient, first row, second row) for the two-row braid blocks.
No pseudo-Anosov search or recognition is used in these tests.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb
from random import Random

from check_braid import braid, central, inv, longitudes, mul, N, U, E
from check_manifold import matmul, shuffle_pairing, TINY_V, TINY


def minor_row(n, terms):
    """Sum of terms (c,), (c,i), (c,i,j) as an ordered integral row."""
    out = Counter()
    for c, *indices in terms:
        assert all(1 <= i <= n for i in indices)
        if not indices:
            out[0, 1] += c
        elif len(indices) == 1:
            out[0, indices[0] + 1] += c
        else:
            i, j = sorted(indices)
            while i and j <= n:
                out[i+1, j+2] -= c
                i, j = i-1, j+1
    return [(c, i, j) for (i, j), c in sorted(out.items()) if c]


def setup(n):
    """Rows with right-hand sides 1, then all zeros."""
    yield [(1, 0, 1)]
    yield [(-1, 1, 2)]
    yield [(1, 0, n+2)]
    for i in range(n):
        yield [(1, 0, i+2), (1, 1, i+3)]


def det(X, i, j):
    a, b = X[i]
    c, d = X[j]
    return a*d-b*c


def evaluate(X, row):
    return sum(c*det(X, i, j) for c, i, j in row)


def telescope():
    count = 0
    for n in range(1, 40):
        # Expand symbolically, neither sampling variable values nor dividing.
        for i, j in combinations_with_replacement(range(1, n+1), 2):
            coeff = Counter()
            for c, a, b in minor_row(n, [(1, i, j)]):
                for s, u, v in [(c, a-2, b-1), (-c, a-1, b-2)]:
                    if 1 <= u <= n and 1 <= v <= n:
                        coeff[tuple(sorted((u, v)))] += s
            assert coeff == Counter({(i, j): 1})
            count += 1
    print(count, "formal quadratic expansions, 1 through 39 variables")
    # Check the converse in arbitrary bases for n=1 over a nonfield.
    mod = 4
    solutions = 0
    rows = list(setup(1))
    for A in product(range(mod), repeat=8):
        X = list(zip(A[::2], A[1::2]))
        if any((evaluate(X, row)-(k == 0)) % mod for k, row in enumerate(rows)):
            continue
        v = evaluate(X, minor_row(1, [(1, 1)])) % mod
        assert evaluate(X, minor_row(1, [(1, 1, 1)])) % mod == v*v % mod
        solutions += 1
    assert solutions == 48*mod
    print(solutions, "raw solutions modulo four to the one-variable chart")
    D = 1 + 59 + comb(60, 2)
    J = comb(63, 4)
    n = 3 + 58*4 + comb(60, 2) + 3
    l = 3 + 58 + comb(60, 2) + 3
    assert (n, l, D, J) == (2008, 1834, 1830, 595665)
    for increment, label in [(0, 'specialized'), (D+J, 'coefficient slots')]:
        m, r = n+increment+3, len(list(setup(n)))+l+2*increment
        g = m+r+7+(J if increment else 0)
        print(label, "rows", m, "tracks for equations", r, "genus", g, "b1", g+1)


def bracket(A, B, p):
    """Negative curvature pairing from two oriented spheres of dimension p."""
    C = Counter(matmul(B, A))
    C.update({k: (-1)**p*v for k, v in matmul(A, B).items()})
    return {k: v for k, v in C.items() if v}


def balanced():
    for p in range(2, 9):
        q = 2*p-1
        shuffle_pairing(p, p)
        if q <= 7:
            shuffle_pairing(q, q)
        for t in range(-8, 9):
            f = bracket({(1, 2): t}, {(2, 3): 1}, p)
            g = bracket({(3, 4): 1}, {(4, 5): 1}, p)
            assert bracket(f, g, q) == ({(1, 5): -t} if t else {})
    print("balanced Whitehead brackets for p = 2,...,8 and -8 <= t <= 8")


def comm(A, B):
    return mul(mul(A, B), mul(inv(A), inv(B)))


def conjugate(A, B):
    return mul(mul(A, B), inv(A))


def bundle():
    rng = Random(44801)
    slope = [1, 0, -1, 2, 0]
    word = braid(slope)
    tests = 0
    for t in range(-4, 5):
        one = [{(0, 1): -1}, {(0, 1): -t}, {(1, 2): -1},
               {(2, 3): -1}, {(3, 4): -1}]
        def random_tail():
            return {(i, j): rng.randrange(-5, 6) for i in range(5)
                    for j in range(i+2, 5)}
        T = random_tail()
        A = [random_tail() | (one[i] if i < U else {}) for i in range(N)]
        A = [mul(a, {}) for a in A]
        C = []
        for i, a in enumerate(A):
            # A single conjugate insertion. Arbitrary higher central errors.
            B = conjugate(A[(i+1) % N], comm(T, a))
            B = mul(B, {(0, 4): rng.randrange(-4, 5)})
            assert all(j-i >= 3 for i, j in B)
            assert comm(a, B) == comm(T, B) == {}
            assert conjugate(random_tail(), B) == B
            c = mul(conjugate(A[(i+2) % N], B), a)
            err = mul(conjugate(T, a), inv(c))
            assert set(err) <= {(0, 4)}
            C.append(c)
        L = central(longitudes(word, C), 5)
        x, y = [[a.get(k, 0) for a in A] for k in [(0, 2), (2, 4)]]
        cup = central(longitudes(word, [mul({}, {(0, 1): -u, (1, 2): -v})
                                        for u, v in zip(x, y)]), 3)
        assert L[:E] == cup[:E]
        for j, row in enumerate(TINY):
            m = sum(c*(x[U+i]*y[U+k]-x[U+k]*y[U+i]) for c, i, k in row)
            assert m == cup[E+j]
            assert L[E+j] == m - TINY_V[j] - slope[j]*t
        tests += N
    print(tests, "tracks on a", len(word), "crossing braid with nine time assignments")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    telescope()
    balanced()
    bundle()

