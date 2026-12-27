"""Exact checks for An Address for Every Tree. Standard library.

Vectors in the weight lattice, and distances squared, are scaled by
m and m^2 respectively. No approximations to square roots are used.
"""

from itertools import product
from math import gcd, prod
from random import Random


def norm(z):
    return sum(v*v for v in z)


def gap_test():
    count = 0
    for m in range(1, 5):
        d = m+1
        for r in range(m):
            for a in product(range(-2, 3), repeat=d):
                z = [i*m+r for i in a]
                S = sum(z)
                if not min(z) <= S <= max(z):
                    continue
                assert norm(z) >= S*S
                if norm(z) == S*S:
                    assert r == 0 and sum(v != 0 for v in z) <= 1
                A = S-z[0]
                assert A % m == 0
                for e in [-1, 0, 1]:
                    v = [S-e*m]+z[1:]
                    change = norm(v)-sum(v)**2-(norm(z)-S*S)
                    assert change == -2*A*(A-m*e) <= 0
                    assert v[0] % m == r and (sum(v)-v[0]) % m == 0
                    if change == 0 and A:
                        assert e*m == A and v == z
                    count += 1
    print("scaled gap identities", count)


def partitions(n, low=1):
    if not n:
        yield ()
    for k in range(low, n+1):
        for s in partitions(n-k, k):
            yield (k,)+s


def model(s, w):
    m = sum(s)
    out = []
    for k, total in zip(s, w):
        t, r = divmod(total, k)
        out += [m*(t+1)-sum(w)]*r+[m*t-sum(w)]*(k-r)
    return tuple(out)


def metric(s, w):
    m = sum(s)
    result = 0
    for k, total in zip(s, w):
        t, r = divmod(total, k)
        result += (k-r)*t*t+r*(t+1)**2
    return m*m*result-m*sum(w)**2


def sub(u, v):
    return tuple(a-b for a, b in zip(u, v))


def totals(s, z):
    answer = []
    i = 0
    for k in s:
        answer.append(sum(z[i:i+k]))
        i += k
    return tuple(answer)


def blocks():
    rng = Random(301226)
    indices, pairs, lifts = 0, 0, 0
    for m in range(1, 13):
        for s in partitions(m):
            g = gcd(*s)
            good = [w for w in product(*(range(k) for k in s)) if sum(w) % g == 0]
            assert len(good)*g == prod(s)
            indices += 1
            for _ in range(120):
                w, y = [tuple(rng.randrange(-50, 51) for _ in s) for _ in range(2)]
                u, v = model(s, w), model(s, y)
                assert model(s, sub(w, s)) == u
                assert sum(u) == sum(v) == 0
                assert norm(sub(u, v)) == metric(s, sub(w, y))
                pairs += 1
            if m <= 6:
                tiny = {}
                for z in product(range(-2, 3), repeat=m):
                    w = totals(s, z)
                    value = m*m*norm(z)-m*sum(z)**2
                    tiny[w] = min(tiny.get(w, value), value)
                    lifts += 1
                for w, minimum in tiny.items():
                    assert metric(s, w) == minimum
    print("orbit indices, all integer partitions through size 12", indices)
    print("simultaneous metric comparisons", pairs)
    print("candidate short lifts, all partitions through size 6", lifts)


def strip():
    for j in range(-30, 31):
        for k in range(-30, 31):
            assert metric((2, 1), (j-k, k-j)) == 9*((3*(j-k)**2+1)//2)
            # Multiply the strip formula by 18 for integral coordinates.
            assert 2*metric((2, 1), (j-k, 0)) == 3*(j-k)**2+9*(j % 2-k % 2)**2
    print("strip checks", 61**2)


if __name__ == "__main__":
    assert __debug__
    gap_test()
    blocks()
    strip()
