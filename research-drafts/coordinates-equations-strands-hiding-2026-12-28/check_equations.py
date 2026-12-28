"""Exact small checks of Equations.tex. Run under leancap-run, standard library."""
from collections import Counter
from itertools import combinations, product
from math import prod


def dot(x, y):
    return (x & y).bit_count() % 2


def span(vectors):
    space = {0}
    for x in vectors:
        space.update([v ^ x for v in space])
    return frozenset(space)


def dimension(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def tuple_counts(blocks, width):
    return Counter(u for block in blocks for u in product(block, repeat=width))


def thresholds(families, limit):
    k = j = None
    for b in range(1, limit + 1):
        left, right = (tuple_counts(side, b) for side in families)
        if k is None and left != right:
            k = b
        if left.keys() != right.keys():
            j = b
            break
    return k, j


def times_x(a):
    """Multiplication by X modulo X^4+X+1."""
    return (a << 1) ^ (19 if a & 8 else 0)


def mult(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = times_x(a)
        b >>= 1
    return v


def trace(a):
    v = 0
    for _ in range(4):
        v ^= a
        a = mult(a, a)
    assert v in (0, 1)
    return v


PAIRS = list(combinations(range(4), 2))
BASIS = [1 << i for i in range(4)]


def wedge(x, y):
    return sum((dot(x, a)*dot(y, b) ^ dot(x, b)*dot(y, a)) << i
               for i, (a, b) in enumerate(combinations(BASIS, 2)))


def apply(images, x):
    value = 0
    for i, col in enumerate(images):
        if x >> i & 1:
            value ^= col
    return value


def exterior_square(images):
    return [wedge(images[i], images[j]) for i, j in PAIRS]


def klein():
    points = range(1, 16)
    left = [span(wedge(x, y) for y in BASIS) for x in points]
    right = []
    for x in points:
        perp = [v for v in points if not trace(mult(x, v))]
        right.append(span(wedge(a, b) for a, b in combinations(perp, 2)))
    assert len(set(left + right)) == 30
    assert all(len(block) == 8 for block in left + right)
    assert thresholds((left, right), 3) == (3, 3)
    g = exterior_square([times_x(a) for a in BASIS])
    gram = [sum(trace(mult(x, y)) << i for i, y in enumerate(BASIS)) for x in BASIS]
    # In basis 01,02,03,12,13,23 taking complements reverses the bits.
    star = [int(f"{x:06b}"[::-1], 2) for x in exterior_square(gram)]
    assert all(apply(star, apply(star, x)) == x for x in range(64))
    assert all(apply(g, apply(star, apply(g, x))) == apply(star, x) for x in range(64))
    for first, second in zip(left, right):
        assert {apply(star, x) for x in first} == second
    for family in (left, right):
        block = family[0]
        orbit = set()
        for _ in range(15):
            orbit.add(block)
            block = frozenset(apply(g, x) for x in block)
        assert set(family) == orbit
    good = 0
    for ell in range(1, 64):
        if any(dot(ell, apply(star, x)) != dot(ell, x) for x in range(64)):
            continue
        images = []
        for i in range(6):
            x, label = 1 << i, 0
            for j in range(15):
                label |= dot(ell, x) << j
                x = apply(g, x)
            images.append(label)
        if dimension(images + [(1 << 15)-1]) == 7:
            good += 1
    assert good
    print(f"Klein: regular orbits of 15 generators, (k,j)=(3,3), "
          f"{good} inversion-compatible functionals")


def segre():
    left = [frozenset(x * (y & 1) + 4*x * (y >> 1) for y in range(4)) for x in range(1, 4)]
    right = [frozenset(x * (y & 1) + 4*x * (y >> 1) for x in range(4)) for y in range(1, 4)]
    assert thresholds((left, right), 2) == (2, 2)
    print("Segre: two families of 3 planes, (k,j)=(2,2)")


def triangular(n):
    return [(i, j) for i in range(n) for j in range(i, n)]


def trace_zero_basis(n):
    return ([1 << (i*n+j) for i, j in triangular(n) if i < j]
            + [1 ^ (1 << (i*n+i)) for i in range(1, n)])


def matvec(matrix, x, n):
    return sum(dot(matrix >> (i*n), x) << i for i in range(n))


def square_shear():
    for n in range(1, 5):
        space = span(trace_zero_basis(n))
        assert len(space) == 2**(n*(n+1)//2 - 1)
        for normal in range(1, 2**n):
            domain = [v for v in range(2**n) if dot(normal, v) == 0]

            def evaluations(t):
                return Counter(tuple(matvec(t ^ m, v, n) for v in domain) for m in space)

            assert evaluations(0) == evaluations(1)
        assert 1 not in space
        print(f"triangular size {n}: {2**n-1} input hyperplanes, group order {len(space)}")


def delay_blocks(k, j):
    h, s = k - 1, j - k
    diag = sum(1 << (h*i+i) for i in range(h))
    matrices = span(1 << (h*i+l) for i, l in triangular(h))
    group = product(matrices, range(2**h), range(2**(2*s)))
    blocks = [[], []]
    for t, nu, a in group:
        half = (1 << s) - 1
        q = dot(a & half, a >> s)
        swap = ((a & half) << s) | (a >> s)
        for eps in (0, 1):
            block = set()
            # Directly translate every element of the starting block.
            for x, u, z in product(range(2**h), range(2), range(2**(2*s))):
                y = matvec(t, x, h)
                c = ((eps ^ q ^ dot(t, diag)) * u) ^ dot(a, z) ^ dot(nu, x)
                block.add((x, y, u, z ^ (swap * u), c))
            blocks[eps].append(block)
    return blocks


def test_delay():
    for j in range(1, 4):
        for k in range(1, j+1):
            sides = delay_blocks(k, j)
            count = 2**(k*(k+1)//2 - 1 + 2*(j-k))
            assert all(len(side) == count for side in sides)
            assert thresholds(sides, j) == (k, j)
            print(f"quadratic delay: all tuple tests through {j}, "
                  f"group order {count}, thresholds {(k, j)}")
    # Test the actual inputs X=I, u=e_k and s extra constraints.
    for k, j in [(2, 4), (3, 4)]:
        sides = delay_blocks(k, j)
        tests = [(1 << i, 0, 0, 0, 0) for i in range(k-1)] + [(0, 0, 1, 0, 0)]
        tests += [(0, 0, 0, 1 << i, 0) for i in range(j-k)]
        counts = [[sum(set(tests[:b]) <= block for block in side)
                   for side in sides] for b in range(k, j+1)]
        assert counts[0][0] - counts[0][1] == 2**(j-k)
        assert counts[-1] == [2**(j-k), 0]
        assert all(min(c) > 0 for c in counts[:-1])
        print(f"quadratic delay: {(k, j)} witness prefixes {counts}")


def test_switch():
    for k, j in [(1, 3), (2, 3), (3, 3)]:
        h = span(1 << (i*k+r) for i, r in triangular(k))
        diag = sum(1 << (k*i+i) for i in range(k))
        for b in range(1, j+1):
            # Basis input prefix in X with Y=0. Slot 0 zero, slot 1 standard basis.
            counts = [0, 0]
            for t, normal in product(h, range(1, 2**j)):
                if any(matvec(t, 1 << i, k) for i in range(min(b, k))):
                    continue
                for eps in range(2):
                    if eps == dot(t, diag) or normal % 2**b == 0:
                        counts[eps] += 1
            assert (counts[0] == counts[1]) == (b < k)
            assert (min(counts) == 0) == (b == j)
        print(f"switch: witness prefixes checked at thresholds {(k, j)}")


def compressed(k):
    def entry(i, j):
        return 1 << (i*k + j)

    z = [0] * k
    z[0], z[-1] = entry(k-1, k-1) | entry(1, 1), entry(0, k-1)
    z[1] = entry(0, 1)
    for i in range(1 + k % 2, k-1, 2):
        z[i] |= entry(i+1, k-1)
        z[i+1] |= entry(i, k-1)
    assert dimension(z) == k
    diag = sum(entry(i, i) for i in range(k))
    assert all(not dot(v, diag) for v in z)
    assert all(not v & entry(i, j) for v in z for j, i in combinations(range(k), 2))
    basis = z[:]
    for v in trace_zero_basis(k):
        if dimension(basis + [v]) > len(basis):
            basis.append(v)
    n = len(basis)
    assert n == k*(k+1)//2 - 1
    polar = [[sum(bool(v & entry(i, j)) << j for j in range(k))
              for v in basis] for i in range(k)]
    assert all(polar[i][i] == 0 for i in range(k))
    assert all(polar[i][l] == polar[l][i] for i, l in combinations(range(k), 2))

    def quadratic(x):
        value = 0
        for i in range(k):
            if x >> i & 1:
                for l in range(i+1, n):
                    if x >> l & 1:
                        value ^= polar[i][l]
        return value

    choices = range(2**n) if k <= 4 else [0] + [1 << i for i in range(n)]
    qvals = {x: quadratic(x) for x in choices}
    for m in choices:
        matrix = apply(basis, m)
        for i in range(k):
            diff = quadratic(m ^ (1 << i)) ^ qvals[m]
            assert diff == (matrix >> (i*k)) & ((1 << k)-1)
    if k <= 4:
        assert dimension([sum(((qvals[x] >> i) & 1) << x for x in choices)
                          for i in range(k)]
                         + [sum(((x >> i) & 1) << x for x in choices)
                            for i in range(n)] + [(1 << (2**n))-1]) == n + k + 1
    return len(choices)


if __name__ == "__main__":
    segre()
    klein()
    square_shear()
    test_delay()
    test_switch()
    tests = [compressed(k) for k in range(3, 13)]
    print(f"compression k=3..12: translations checked {tests}")
    assert [prod(1 + 2**i for i in range(1, k)) for k in range(1, 6)] == [1, 3, 15, 135, 2295]
