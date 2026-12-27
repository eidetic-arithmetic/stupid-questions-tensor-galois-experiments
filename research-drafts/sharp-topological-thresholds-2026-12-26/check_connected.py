"""Finite algebra controls for Connected.tex. Does not simulate surgery."""
from itertools import product
from random import Random


def sign(n):
    return (-1)**n


def gram(A, B):
    return [[sum(x*y for x, y in zip(r, c)) for c in B] for r in A]


def chart(k, xi, shear):
    I = [[int(i == j) for i in range(k)] for j in range(k)]
    rows = I+[[x]+[0]*(k-1) for x in xi]
    # Mix the two hidden coordinates before evaluating, using inverse shears.
    A = [[r[0], r[1]+shear*r[0]] for r in rows] if k == 2 else rows
    B = [[r[0]-shear*r[1], r[1]] for r in rows] if k == 2 else rows
    M = gram(A, B)
    assert M == gram(rows, rows)
    assert [r[:k] for r in M[:k]] == I
    assert all(M[k+i][0] == x == M[0][k+i] for i, x in enumerate(xi))
    assert all(M[k+i][k+j] == x*y for i, x in enumerate(xi) for j, y in enumerate(xi))
    return A, B, M


def check_signs():
    rng = Random(74309)
    tested = 0
    for k, parity in [(1, 0), (2, 0), (2, 1)]:
        for r in range(100):
            A, B, M = chart(k, [rng.randrange(-10, 11) for _ in range(5)], r-50)
            n = len(A)
            # Columns give independent coordinate readings with coefficients
            # for the three labels U_i, Y_j, E_s.
            L = [[[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]
                 for _ in range(4)]
            xU, yY = [a[0] for a in A], [b[0] for b in B]
            yU = [a[1] for a in A] if k == 2 else [0]*n
            xY = [sign(parity)*b[1] for b in B] if k == 2 else [0]*n
            for layer in L:
                direct = sum(layer[i][j]*M[i][j] for i, j in product(range(n), repeat=2))
                evaluate = sum(layer[i][j]*(xU[i]*yY[j]+sign(parity)*yU[i]*xY[j])
                               for i, j in product(range(n), repeat=2))
                assert direct == evaluate
                if k == 1:
                    assert 2*direct == sum(layer[i][j]*(xU[i]*yY[j]+yY[j]*xU[i])
                                           for i, j in product(range(n), repeat=2))
                tested += 1
    print("integer chart readings", tested, "including both interchange signs")


def degrees():
    cup = massey = collisions = 0
    for b in range(2, 41):
        for a in range(1, b+1):
            for c in range(1, a+1):
                N = a+b+c
                assert 2*a < N and N-a > b and a+1 < a+b
                assert min(a+c, N-a, N-c) > a
                assert max(a+c, b+c, a+b) < N
                cup += 1
        p = b
        q = 2*p-1
        for c in range(1, p+1):
            N = 2*q+c
            possible = {c, p, q, q+c, N-p, 2*q}
            assert (3*p-2 in possible) == (c == p-1)
            assert (2*p in possible) == (c == 1)
            assert q+c > q and 2*q > q+c
            assert (p+c == q) == (c == p-1)
            collisions += int(c == p-1)
            massey += 1
    print("cup dimension triples", cup, "Massey pairs", massey,
          "length-three collisions", collisions)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_signs()
    degrees()
