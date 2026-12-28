"""Exact checks for Three Strands. Run with leancap-run python3 -B.

The linear algebra is over the prime field with 1009 elements. int64
products are reduced after every pair of matrices, with each small
contraction at most 25 * 1008**2 after reduction of both factors.
A last unreduced factor in each gradient contribution is allowed.
The count calculations at the end use Python integers throughout.
"""

from functools import lru_cache
from itertools import combinations, product

import numpy as np

p = 1009
state = 159


def random_array(shape):
    global state
    result = []
    for _ in range(int(np.prod(shape))):
        state = (state * 1664525 + 1013904223) % 2**32
        result.append((state >> 16) % p)
    return np.array(result, dtype=np.int64).reshape(shape)


# Each of the six roots of the same colored cycle, taking r first.
def root(w, i):
    return tuple(w[(i + (-1) ** i * j) % 6] for j in range(6))


def orbit(w):
    return [root(w, i) for i in range(6)]


words = [w for w in product(range(4), repeat=6) if min(orbit(w)) == w]
index = {v: i for i, w in enumerate(words) for v in orbit(w)}


# Group by also allowing independent odd-position rotation.
def components():
    out = {}
    for i, (a, b, c, d, e, f) in enumerate(words):
        inds = (i, index[a, d, c, f, e, b], index[a, f, c, b, e, d])
        out[tuple(sorted(inds))] = None
    F = []
    G = []
    for key in out:
        js = sorted(set(key))
        F.append(js)
        G.extend((j, js[0]) for j in js[1:])
    assert sorted(i for group in F for i in group) == list(range(720))
    assert len(F) == 300 and len(G) == 420
    return F, G


def jac(X):
    A = np.zeros((len(words), *X.shape), dtype=np.int64)

    @lru_cache(None)
    def prod(t, m, l, c, b):
        return ((((((X[t] @ X[m].T) % p) @ X[l]) % p) @ X[c].T) % p) @ X[b]

    for i, w in enumerate(words):
        for a, b, c, l, m, t in orbit(w):
            A[i, a] += prod(t, m, l, c, b)
    return A.reshape(len(words), -1) % p


def gauss(A, kernel=False):
    A = A.copy()
    piv = []
    for i in range(A.shape[1]):
        rank = len(piv)
        rows = np.flatnonzero(A[rank:, i])
        if rows.size == 0:
            continue
        j = rank + rows[0]
        if j != rank:
            A[[rank, j]] = A[[j, rank]]
        b = pow(int(A[rank, i]), -1, p)
        A[rank, i:] = A[rank, i:] * b % p
        L = A[rank + 1 :, i:]
        L -= L[:, 0, None] * A[rank, i:]
        L %= p
        piv.append(i)
        if len(piv) == A.shape[0]:
            break
    if not kernel:
        return len(piv)
    free = sorted(set(range(A.shape[1])) - set(piv))
    K = np.zeros((A.shape[1], len(free)), dtype=np.int64)
    K[free] = np.eye(len(free), dtype=np.int64)
    for r, i in reversed(list(enumerate(piv))):
        K[i] = -A[r, i + 1 :] @ K[i + 1 :] % p
    assert not (A @ K % p).any()
    return K


def hessian(X, U, A):
    # d/dt J(X+tU)|0. 60 f'(0)=-137 f(0)+300f(1)-300f(2)+200f(3)-75f(4)+12f(5)
    return (
        -137 * A
        + sum(
            c * jac((X + t * U) % p) for t, c in enumerate([300, -300, 200, -75, 12], 1)
        )
    ) % p


def test(e, f):
    X = random_array((4, e, f))
    A = jac(X)
    joint = gauss(A)
    print("Hexagon", X.shape, "Jacobian", A.shape, "rank", joint)
    assert joint == 564
    F, G = components()
    P = np.array([A[ix].sum(axis=0) for ix in F]) % p
    Q = np.array([A[i] - A[j] for i, j in G]) % p
    K, L = gauss(P, True), gauss(Q, True)
    assert K.shape == (900, 600) and L.shape == (900, 480)
    assert not (Q @ L % p).any()
    print("Separate ranks", 900 - K.shape[1], 900 - L.shape[1])
    M = A
    for expected in [708, 720]:
        U = (K @ random_array((K.shape[1],)) % p).reshape(X.shape)
        assert not (P @ U.reshape(-1) % p).any()
        B = hessian(X, U, A)
        C = B @ L % p
        M = np.concatenate([M, C], axis=1)
        r = gauss(M.T)
        print("After mixed derivatives", r)
        assert r == expected


def slices(masks):
    return np.array(
        [[(m >> i) & 1 for i in range(4)] for m in masks], dtype=object
    ).reshape(4, 2, 2)


def quarter(masks):
    X = slices(masks)
    ix = range(4)
    gram = X.reshape(4, 4) @ X.reshape(4, 4).T
    Y = {(i, a): X[i] @ X[a].T for i, a in product(ix, repeat=2)}
    ps = list(combinations(ix, 2))

    def minus(C):
        terms = [(i, j, C[i, j]) for i, j in product(ix, repeat=2) if C[i, j]]

        def turn(i, j, k, l):
            return sum(
                ac * bu * np.trace(Y[i, a] @ Y[j, b] @ Y[k, c] @ Y[l, u])
                for a, c, ac in terms
                for b, u, bu in terms
            )

        M = np.array(
            [[turn(i, j, k, l) - turn(i, l, k, j) for j, l in ps] for i, k in ps],
            dtype=object,
        )
        assert not (M + M.T).any()
        return M

    A = minus(np.eye(4, dtype=object))
    B = minus(gram)
    H2 = np.array(
        [
            [
                gram[i, j] * (k == l)
                - gram[i, l] * (k == j)
                - gram[k, j] * (i == l)
                + gram[k, l] * (i == j)
                for j, l in ps
            ]
            for i, k in ps
        ],
        dtype=object,
    )
    return np.trace(A @ A @ A @ B @ A @ H2)


def chain():
    X = slices([1, 2, 4, 9])
    triples = list(product(range(4), repeat=3))
    perm = [triples.index((i, u, k)) for i, k, u in triples]

    def entry(x, y):
        M = np.eye(2, dtype=object)
        for a, b in zip(x, y):
            M = M @ X[a] @ X[b].T
        return np.trace(M)

    T = np.array([[entry(x, y) for y in triples] for x in triples], dtype=object)
    assert np.array_equal(T.T, T[perm, :][:, perm])

    def close(S):
        return np.trace(S[:, perm] @ (S @ S)[:, perm] @ (S @ S @ S)[:, perm])

    return (close(T[:, perm] @ T @ T), close((T @ T)[:, perm] @ T))


if __name__ == "__main__":
    for slots, expected in [
        ((1, 2, 4, 9), 0),
        ((1, 4, 8, 3), 0),
        ((1, 2, 8, 5), 0),
        ((1, 2, 4, 11), 160),
    ]:
        value = quarter(slots)
        print("Rank 46", slots, "difference", value)
        assert value == expected
    values = chain()
    print("Rank 108", *values)
    assert values == (370213856848748916, 370213854815569140)
    test(9, 25)
