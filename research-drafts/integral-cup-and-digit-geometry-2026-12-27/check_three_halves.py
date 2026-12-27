"""Exact finite checks for Three Halves on the Rauzy Gasket.

Coprime column sums specify the two-letter words. All pressure,
shift and derivative comparisons here use integers or Fractions.
"""
from fractions import Fraction as F
from itertools import groupby, product
from math import gcd
from random import Random


def word(u, v):
    out = []
    while u != v:
        if v > u:
            v -= u
            out.append("A")
        else:
            u -= v
            out.append("B")
    assert u == 1
    return "".join(reversed(out))


def matrix(w):
    a, b, c, d = 1, 0, 0, 1
    for letter in w:
        if letter == "A":
            b, d = a+b, c+d
        else:
            a, c = a+b, c+d
    assert a*d-b*c == 1
    return a, b, c, d


def make(u, v, k):
    middle = word(u, v)
    assert middle.endswith("A")
    a, b, c, d = matrix(middle)
    assert a+c == u and b+d == v
    a, b, c, d = matrix("AAB"+middle)
    assert 3*u <= a+c <= 4*u and 3*v <= b+d <= 4*v
    return a+b*k, b, c+d*k, d


def theta(M):
    return F(sum(M[2:]), sum(M))


def test_separation():
    count = 0
    for k, R in product([512, 777, 20000, 10**8], [16, 32, 64, 128, 256]):
        dirs = []
        seen = set()
        for u in range(R, 2*R):
            for v in range(u+1, 2*R+1):
                if gcd(u, v) != 1:
                    continue
                M = make(u, v, k)
                a, b, c, d = M
                assert (b, d) not in seen
                seen.add((b, d))
                assert 3*R*k <= a+c <= sum(M) <= 24*R*k
                assert 3*R <= b+d <= 8*R
                assert F(1, 4) <= theta(M) <= F(1, 3)
                dirs.append(theta(M))
                count += 1
        dirs.sort()
        assert len(dirs) > R**2/5
        assert min(a-b for a, b in zip(dirs[1:], dirs)) >= F(1, 128*R*R)
    print("coprime words and separated directions", count)


def add_word(raw, first, k):
    w = "AAB"+raw+"B"*k
    return w.replace("A", first)


def test_turns():
    rng = Random(20261227)
    checked = 0
    for _ in range(200):
        prescribed = [rng.randint(1, 100) for _ in range(12)]
        blocks = []
        for j, k in enumerate(prescribed):
            u = rng.randrange(1, 100)
            v = rng.randrange(u+1, 250)
            while gcd(u, v) != 1:
                v += 1
            blocks.append(add_word(word(u, v), "AC"[j % 2], k))
        runs = [(p, len(list(g))) for p, g in groupby("".join(blocks)+"A")]
        actual = [runs[i][1] for i in range(1, len(runs)-1)
                  if runs[i-1][0] != runs[i+1][0]]
        assert actual == prescribed
        checked += len(actual)
    print("successive prescribed turns", checked)


def normalized(M, y, z):
    a, b, c, d = M
    alpha, beta, gamma = 1-y, 1-z, 1-y-z
    out = (a*alpha+b*beta-gamma, c*alpha+d*beta-gamma, gamma)
    return out[1]/sum(out), out[2]/sum(out), sum(out)


def derivatives(M, y, z, eta):
    a, b, c, d = M
    s, t = a+c, b+d
    first, second, H = normalized(M, y, z)
    den = s*(1-y)+t*(1-z)
    w = (first+second)/(1+second)
    assert w-theta(M) == (y-z)/den/(s+t)
    u = -(s*z+t*(1-z))/H**2
    v = -(s*(1-y)+t*y)/H**2
    g, h = (1-z)/den**2, -(1-y)/den**2
    dy = (1+second)*g-(1-w)*u
    dz = (1+second)*h-(1-w)*v
    assert abs(dy*v-dz*u) == 1/H**3
    return u+eta*dy, v+eta*dz

def test_derivative():
    rng = Random(20261228)
    count = 0
    for k in [40, 100, 1000, 10**7]:
        N = k**3
        for _ in range(800):
            u = rng.randrange(k*k, 2*k*k)
            v = rng.randrange(u+1, 2*k*k+1)
            while gcd(u, v) != 1:
                u -= 1
            M = make(u, v, k)
            y = F(rng.randrange(501), 1000)
            z = F(rng.randrange(11), 10*k)
            eta = F(rng.randrange(51), 100)
            y1, z1 = F(rng.randrange(501), 1000), F(rng.randrange(251), 1000)
            Y, Z, H = normalized(M, y, z)
            Y1, Z1, H1 = normalized(M, y1, z1)
            a, b = derivatives(M, y, z, eta)
            assert (Z1-Z+eta*(Y1-Y))*H1 == H*(a*(y1-y)+b*(z1-z))
            assert F(1, 32) <= k*a/b <= 8
            assert F(1, 300) <= -b*N <= 3
            assert 0 <= Y <= F(1, 2) and 0 <= Z <= F(2, N)
            count += 1
    print("exact strip, denominator and Jacobian tests", count)


def test_exponents():
    count = 0
    for T, tau in product(range(1, 30), repeat=2):
        values = [F(3*T+D+max(0, D-tau), 2*T+D) for D in range(2*tau+1)]
        assert values[0] == values[-1] == F(3, 2)
        assert min(values) == values[tau] == 1+F(T, 2*T+tau)
        count += len(values)
    print("intermediate radius exponents", count)


if __name__ == "__main__":
    assert __debug__
    test_separation()
    test_turns()
    test_derivative()
    test_exponents()
