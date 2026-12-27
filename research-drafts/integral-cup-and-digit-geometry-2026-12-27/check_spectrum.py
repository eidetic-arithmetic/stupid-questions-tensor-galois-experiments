"""Exact companion calculations for The Dimension Triangle. Uses SymPy."""
from fractions import Fraction as F
from itertools import product
from random import Random

from sympy import Matrix, eye, ones, symbols


def matrices(d, p, k):
    M, C = eye(d), eye(d+1)
    for i in range(d):
        if i != p:
            M[p, i] = k
    C[p, p] = k+1
    C[p, d] = C[d, p] = k
    C[d, d] = k-1
    N = C.copy()
    N[:, d] = -N[:, d]
    return M, C, N


def algebra():
    checks = polynomials = 0
    rng = Random(27122026)
    t = symbols('t')
    for d in range(3, 10):
        B = ones(d)-eye(d)
        I = eye(d).col_join(ones(1, d))
        M = eye(d)
        C, N = eye(d+1), eye(d+1)
        prev = None
        for _ in range(35):
            p = rng.choice([j for j in range(d) if j != prev])
            prev = p
            A, D, E = matrices(d, p, rng.randint(1, 24))
            M, C, N = M*A, C*D, N*E
            W = N*I
            assert W == I*W[:d, :]
            assert M.T*B*W[:d, :] == B
            assert all(abs(n) <= c for n, c in zip(N, C))
            checks += 1
        T = Matrix(d, d, lambda i, j: int((i-j) % d == 1))
        R = eye(d+1)
        R[:d, :d] = T
        for k in [1, 2, 3, 17, 1234]:
            A, D, _ = matrices(d, 0, k)
            f = t**d-k*sum(t**i for i in range(1, d))-1
            g = t**(d+1)-(k-1)*t**d-(k+1)*t-1
            assert (A*T).charpoly(t).as_expr() == f
            assert (D*R).charpoly(t).as_expr() == g
            polynomials += 2
    print("signed prefix products", checks)
    print("characteristic polynomials", polynomials)


def split(segments, x, p, k):
    d = len(x)
    y = x.copy()
    q = sum(x)-x[p]
    y[p] -= k*q
    r = y.index(max(y))
    assert r != p and sum(y) < 2*y[r]
    W, Z = y[p], q-y[r]
    result = []
    starts = []
    for a, b, i in segments:
        if i not in (p, d):
            result.append((a, b, i))
            continue
        m = k-(i == d)
        for _ in range(m):
            starts.append(a)
            result.extend([(a, a+W, p), (a+W+Z, a+q-Z, d)])
            a += q
        assert a+W == b
        result.append((a, b, p))
    assert all(b-a >= q for a, b in zip(starts, starts[1:]))
    assert all(a < b for a, b, _ in result)
    assert all(b <= c for (_, b, _), (c, _, _) in zip(result, result[1:]))
    assert len(segments)+2*len(starts) == len(result)
    return result, y


def counts():
    rng = Random(281226)
    tests = copies = 0
    for d in range(3, 8):
        for _ in range(12):
            labels = list(range(d))
            rng.shuffle(labels)
            ks = [rng.randint(1, 3) for _ in labels]
            x = [1]*d
            x[labels[0]] = d
            for p, k in reversed(list(zip(labels, ks))):
                x[p] += k*(sum(x)-x[p])
            seg = [(sum(x[:i]), sum(x[:i+1]), i) for i in range(d)]
            h = Matrix([[1]*d+[0]])
            for p, k in zip(labels, ks):
                seg, x = split(seg, x, p, k)
                h *= matrices(d, p, k)[1]
                counters = [0]*(d+1)
                for a, b, i in seg:
                    assert b-a == (x[i] if i < d else 2*max(x)-sum(x))
                    counters[i] += 1
                assert counters == list(h)
                copies += len(seg)
                tests += 1
    print("exact interval stages, pieces", tests, copies)


def exclusion():
    pairs = 0
    for d in range(3, 9):
        for k, j in product((1, 2, 3, 59, 10**5), repeat=2):
            A = matrices(d, 0, k)[1]
            B = matrices(d, 1, 1)[1]
            C = matrices(d, 2, j)[1]
            T = A*B*C
            for i in (0, d):
                assert T[i, :] == (A*B)[i, :]
                assert T[i, 0] == k+(i == 0)
                assert T[i, 1] == k-(i == d)
            for i in range(1, d):
                assert A[i, :] == eye(d+1)[i, :]
            assert max(sum(T[i, :]) for i in range(d+1)) <= 5*(k+j)
            pairs += 1
    print("two-scale block identities", pairs)


def parameters():
    tested = 0
    for n in range(2, 101):
        for i in range(1, n):
            s = F(i, n)
            for j in range(i+1, n+1):
                t = F(j, n)
                r = s/(1-t+s)
                a = (t-s)/(1-t+s)
                b = a/s
                assert r/(1+a) == (r+a)/(1+a+b) == s
                assert (r+a)/(1+a) == t
                assert ((r+b)/(1+a+b) <= t) == (s+t >= 1)
                assert (2*r >= 1) == (s+t >= 1)
                if s+t >= 1:
                    assert r <= t and s <= r and 0 < a <= b
                tested += 1
    print("off-diagonal rational pairs with multiplicity", tested)


if __name__ == "__main__":
    assert __debug__
    algebra()
    counts()
    exclusion()
    parameters()
