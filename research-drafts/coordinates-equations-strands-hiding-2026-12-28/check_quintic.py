"""Exact certificate for Theorem 5.1 of Equations.tex.

Use only integer arithmetic in Q(zeta_41) and the five residue coordinates.
The optional --lattice pass enumerates by trace bounds without the norm-ideal
count or orbit representatives. Run under leancap-run for that pass.
"""
import argparse
from collections import Counter
from itertools import product
from math import isqrt


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(n, x):
    return tuple(n * a for a in x)


def sub(x, y):
    return add(x, scale(-1, y))


def shift(x, i=1):
    """Galois action on period coefficients. Residues move the opposite way."""
    i %= 5
    return x[-i:] + x[:-i]


def mod(x):
    return tuple(a % 3 for a in x)


ONE = (-1,) * 5
ZERO = (0,) * 5
THETA = (1, 1, -1, 0, -1)
DELTA = sub(scale(-1, ONE), THETA)
H = {pow(3, h, 41) for h in range(8)}
COSETS = [{pow(6, i, 41) * h % 41 for h in H} for i in range(5)]
assert len(H) == 8 and 73 % 41 in H and 73 % 3 == 1
assert set.union(*COSETS) == set(range(1, 41))


def period_product(x, y):
    """Multiply two sums of roots of unity. Subtract the constant by Phi_41."""
    left = {a: x[i] for i, coset in enumerate(COSETS) for a in coset}
    right = {a: y[i] for i, coset in enumerate(COSETS) for a in coset}
    coeffs = [0] * 41
    for a in left:
        for b in right:
            coeffs[(a + b) % 41] += left[a] * right[b]
    result = []
    for coset in COSETS:
        value, = {coeffs[a] - coeffs[0] for a in coset}
        result.append(value)
    return tuple(result)


def evaluate(poly, value):
    result = ZERO
    for c in poly:
        result = add(period_product(result, value), scale(c, ONE))
    return result


def make_residues():
    eps = [shift(DELTA, 3 - i) for i in range(5)]
    total = ZERO
    for i, x in enumerate(eps):
        total = add(total, x)
        for j, y in enumerate(eps):
            assert mod(period_product(x, y)) == (mod(x) if i == j else ZERO)
    assert mod(total) == mod(ONE)
    assert -sum(DELTA) % 3 == 1
    table = {}
    for word in product(range(3), repeat=5):
        coeff = tuple(sum(w * e[i] for w, e in zip(word, eps)) for i in range(5))
        table[mod(coeff)] = word
    assert len(table) == 3**5
    for coeff, word in table.items():
        assert table[shift(coeff)] == shift(word, -1)
    return table


RESIDUE = make_residues()
A = (0, 0, 0, 1, 0)
B = (0, 1, -1, 0, 0)
C = (1, -1, -1, 0, 0)


def lifted_plane(v):
    return {mod(add(add(scale(i, A), scale(j, v)), scale(t, ONE)))
            for i, j, t in product(range(3), repeat=3)}


LEFT = lifted_plane(B)
RIGHT = lifted_plane(C)


def check_unary():
    def translates(plane):
        return [frozenset(shift(x, i) for x in plane) for i in range(5)]

    left, right = translates(LEFT), translates(RIGHT)
    assert len(LEFT) == len(RIGHT) == 27
    assert len(set(left + right)) == 10
    assert {(x[2], x[4], x[0], x[3], x[1]) for x in LEFT} == RIGHT
    hist = Counter()
    for word in product(range(3), repeat=5):
        n = sum(word in plane for plane in left)
        assert n == sum(word in plane for plane in right)
        hist[n] += 1
    print(f"unary agreement on all 243 words, count histogram {sorted(hist.items())}")
    print("10 distinct translates, local permutation (1 3)(2 5) verified")


def memberships(u, v):
    x, y = RESIDUE[mod(u)], RESIDUE[mod(v)]
    return (int(x in LEFT and y in LEFT), int(x in RIGHT and y in RIGHT))


def check_polynomial():
    x = scale(3, THETA)
    y = sub(shift(x, 2), shift(x))
    assert evaluate([1, 0, -738, 5535, 19926, 9963], x) == ZERO
    assert evaluate([-5, -12, 3645, -20142, -106272], x) == scale(2187, y)
    assert len({shift(x, i) for i in range(5)}) == 5
    counts = (0, 0)
    for i in range(5):
        u = shift(THETA, i)
        v = sub(shift(u, 2), shift(u))
        counts = add(counts, memberships(u, v))
    assert counts == (1, 0)
    print(f"quintic and linear graph equation, solution counts {counts}")


def rotate(u, v):
    numerators = sub(u, scale(3, v)), add(u, v)
    assert all(x % 2 == 0 for row in numerators for x in row)
    return tuple(tuple(x // 2 for x in row) for row in numerators)


def orbit(u, v):
    for i, sign in product(range(5), (1, -1)):
        start = shift(u, i), scale(sign, shift(v, i))
        pair = start
        for _ in range(6):
            yield pair
            pair = rotate(*pair)
        assert pair == start


ROWS = [
    (scale(7, ONE), scale(9, ONE), "11111", "00000"),
    ((-4, -2, 2, -1, -2), (-2, -2, -2, -1, -4), "11122", "01001"),
    ((-6, -3, -1, -4, 0), (-4, -3, -5, -4, -4), "12122", "22100"),
    ((-5, -5, -4, 0, -4), (-5, -5, -4, -4, -6), "22212", "20001"),
]


def check_orbits():
    all_pairs = set()
    counts = (0, 0)
    for u, v, a, b in ROWS:
        assert RESIDUE[mod(u)] == tuple(map(int, a))
        assert RESIDUE[mod(v)] == tuple(map(int, b))
        pairs = set(orbit(u, v))
        assert pairs.isdisjoint(all_pairs)
        all_pairs.update(pairs)
        row_counts = (0, 0)
        for x, y in pairs:
            assert add(period_product(x, x), scale(3, period_product(y, y))) == scale(292, ONE)
            row_counts = add(row_counts, memberships(x, y))
        print(f"residues {a} {b}, orbit {len(pairs)}, contributions {row_counts}")
        counts = add(counts, row_counts)
    assert len(all_pairs) == 6 * 2**5 and counts == (12, 24)
    print(f"x^2 + 3 y^2 = 2628, solution counts {counts}")
    return all_pairs


def bounded_squares(cap):
    """Enumerate Tr(x^2)<=cap in the full ring of integers.

    The period Gram matrix is 41 I - 8 J with determinant 41^4, the field
    discriminant (41 is totally and tamely ramified, all other primes are
    unramified). Thus periods form an integral basis. Write x = r - h with
    r's last coefficient zero. Centering gives
        5 Tr(x^2) = 5 Tr(r^2) - sum(r)^2 + (5h + sum(r))^2.
    A coefficient difference is at most sqrt(2 cap / 41) in magnitude,
    by bounding its dot product with the centered coefficient vector.
    """
    basis = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    table = [[period_product(a, b) for b in basis] for a in basis]
    assert all(-sum(table[i][j]) == 41 * (i == j) - 8
               for i, j in product(range(5), repeat=2))
    bound = isqrt(2 * cap // 41)
    for head in product(range(-bound, bound + 1), repeat=4):
        r = head + (0,)
        s = sum(r)
        rad = 5 * cap - 41 * (5 * sum(a*a for a in r) - s*s)
        if rad < 0:
            continue
        rr = tuple(sum(r[i] * r[j] * table[i][j][k]
                       for i, j in product(range(4), repeat=2)) for k in range(5))
        t = isqrt(rad)
        for h in range(-((t + s) // 5), (t - s) // 5 + 1):
            x = tuple(a + h for a in r)
            square = tuple(b - 2*h*a - h*h for a, b in zip(r, rr))
            assert -sum(square) <= cap
            yield x, square


def check_lattice(expected):
    targets = {}
    n = 0
    for v, vv in bounded_squares(5 * 292 // 3):
        targets.setdefault(sub(scale(292, ONE), scale(3, vv)), []).append(v)
        n += 1
    found = set()
    m = 0
    for u, uu in bounded_squares(5 * 292):
        for v in targets.get(uu, ()):
            found.add((u, v))
        m += 1
    assert found == expected
    print(f"independent trace enumeration: {m} first and {n} second candidates, "
          f"same {len(found)} pairs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lattice", action="store_true")
    args = parser.parse_args()
    check_unary()
    check_polynomial()
    solutions = check_orbits()
    if args.lattice:
        check_lattice(solutions)
