"""Exact checks for States.tex, with signed coordinate maps on row vectors."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod


def digits(n, base, L):
    return tuple(n//base**i % base for i in range(L))


def trit_row(state):
    # Only bits after the last question remain visible.
    first = max((i+1 for i, a in enumerate(state) if a == 2), default=0)
    return (1,)+tuple(1 if i < first else (-1)**a for i, a in enumerate(state))


def step(L, state, i, a):
    scan = digits(a, 3, L if i else 1)
    sign = 1
    for v in scan:
        if v == 2 and state[0] == 1 and 2 not in state:
            sign = -sign
        state = state[1:]+(v,)
    if i:
        state = digits(a//(2 if i == 1 else 5), 3, L)
    return state, sign


def linear(L, i, a):
    """Return ±(index+1) for each output coordinate."""
    if i == 0:
        if a == 2:
            return (2,)*(L+1)
        return (1,)+tuple(range(3, L+2))+((-1)**a,)
    low = digits(a, 3, L)
    k = low.index(2)+2 if 2 in low else 1
    new = digits(a//(2 if i == 1 else 5), 3, L)
    return tuple(k*y for y in trit_row(new))


def apply(row, M):
    return tuple(row[x-1] if x > 0 else -row[-x-1] for x in M)


def question(L):
    m = 3**L
    b = (3, 2*m, 5*m)
    states = list(product(range(3), repeat=L))
    words = list(product(range(3), repeat=L))
    rows = {trit_row(t) for t in states}
    assert len(rows) == 2**L
    gram = [[sum(v[i]*v[j] for v in rows) for i in range(L+1)] for j in range(L+1)]
    assert all(x == 2**L*(i == j) for i, row in enumerate(gram) for j, x in enumerate(row))

    # All short futures, computed by costs only, attain the stated profiles.
    for t in states:
        for w in words:
            u, sign = t, 1
            for a in w:
                u, s = step(L, u, 0, a)
                sign *= s
            assert u == w
            assert sign == trit_row(t)[w.index(2)+1 if 2 in w else 0]
    # Compare every state and every letter with the coordinate presentation.
    for i, size in enumerate(b):
        for a in range(size):
            M = linear(L, i, a)
            for n in range(m):
                t = digits(n, 3, L)
                u, s = step(L, t, i, a)
                assert u == digits((n+m*a)//size, 3, L)
                assert apply(trit_row(t), M) == tuple(s*x for x in trit_row(u))

    # Compare all matrix entries in every exchange, including the global sign.
    count = negative = 0
    for i, j in combinations(range(3), 2):
        for n in range(b[i]*b[j]):
            a, c = n % b[i], n//b[i]
            d, f = n % b[j], n//b[j]
            X = apply(linear(L, i, a), linear(L, j, c))
            Y = apply(linear(L, j, d), linear(L, i, f))
            assert X == Y or X == tuple(-z for z in Y)
            u, x = step(L, (0,)*L, i, a)
            _, y = step(L, u, j, c)
            v, z = step(L, (0,)*L, j, d)
            _, w = step(L, v, i, f)
            assert X == tuple(x*y*z*w*t for t in Y)
            count += 1
            negative += X != Y
    print(f"L={L}: {len(rows)} row lines, Gram={2**L} I_{L+1}, {count} squares, {negative} minus")

def step_path(b, M, steps, value):
    """Return the two endpoints, the projected translation and the dilation."""
    t, z, P = value % M, 0, 1
    for i in steps:
        a = value//P//M % b[i]
        z += a*P
        t = (t+M*a)//b[i]
        P *= b[i]
    assert t == value//P % M and z == value//M % P
    return value % M, t, z, P


def path_check(b, M):
    checked = 0
    for word in [(0,), (1,), (0, 1), (0, 0, 1), (1, 1, 0)]:
        P = prod(b[i] for i in word)
        for m in range(1, 2*M*min(P, 199)+1):
            u, v, left, _ = step_path(b, M, word, m-1)
            t, w, right, _ = step_path(b, M, word, m)
            assert (u, t) == ((m-1) % M, m % M)
            assert (t, w, right, P) == step_path(b, M, tuple(reversed(word)), m)
            # In the affine group D(m) projects to a translation by -1
            # at mesh wrap and to 0 elsewhere. Compare the actual paths.
            if m % P:
                assert v == w and left-right == -(m % M == 0)
            else:
                assert left+P*(-(m//P % M == 0))-right == -(m % M == 0)
            checked += 1
    print(f"Mesh {M} on {b}, {checked} projected adjacent paths")


def small_orbits(b):
    """c_12=1/2, alpha_3=1/2. The possible orbit of zero bounds d by 4."""
    orbits = {}
    for length in range(1, 5):
        modulus = b[0]**length-1
        for n in range(modulus):
            x = Fraction(n, modulus)
            if gcd(x.denominator, prod(b)) != 1:
                continue
            points = [x]
            readings = {x: (0, 0)}
            J = set()
            for y in points:
                for i, base in enumerate(b):
                    v = (base*y+Fraction(i == 2, 2)) % 1
                    coord = tuple((a+int(i == j)) % 2 for j, a in enumerate(readings[y]))
                    if v not in readings:
                        readings[v] = coord
                        points.append(v)
                    else:
                        J.add(tuple((a-z) % 2 for a, z in zip(coord, readings[v])))
                if len(points) > 4:
                    break
            if len(points) <= 4:
                nonzero = any((a*d-bb*c) % 2 for a, bb in J for c, d in J)
                orbits[tuple(sorted(points))] = len(points)*(1+nonzero)
    best = min(orbits.values())
    print(f"Signs at c12 and alpha3 on {b}: {len(orbits)} orbits through size 4, minimum {best}")
    return best


if __name__ == "__main__":
    assert __debug__
    for size in range(1, 5):
        question(size)
    for radices, mesh in [((2, 3), 1), ((2, 3), 5), ((12, 18), 36),
                          ((12, 18), 35), ((6, 10), 14), ((4, 12), 21)]:
        path_check(radices, mesh)
    assert small_orbits((3, 5, 13)) == 4
    assert small_orbits((3, 11, 13)) == 2
    print("All checks passed")
