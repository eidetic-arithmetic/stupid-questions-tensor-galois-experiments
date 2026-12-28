"""Exact small checks for The Common Part. Standard library, no search data.

Run with leancap-run python3 -B check_common_part.py. Enumerate all ambient
r-spaces by reduced echelon form and filter by Q, independently of the
description in terms of graphs of alternating forms.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod


def points(dimension, q):
    return (q**dimension - 1) // (q - 1)


def gaussian(dimension, rank, q):
    return prod(q**dimension - q**i for i in range(rank)) // prod(
        q**rank - q**i for i in range(rank)
    )


class Space:
    """Coordinate model for q = 2, 3, 4. For 4 use X^2+X+1."""
    def __init__(self, q):
        assert q in (2, 3, 4)
        self.q = q
        self.add = self.binary if q == 4 else lambda x, y: (x + y) % q
        self.mul = self.gf4_mul if q == 4 else lambda x, y: (x * y) % q
        for a, b, c in product(range(q), repeat=3):
            assert self.mul(a, self.add(b, c)) == self.add(self.mul(a, b), self.mul(a, c))
            assert self.mul(a, self.mul(b, c)) == self.mul(self.mul(a, b), c)
        assert all(any(self.mul(a, b) == 1 for b in range(q)) for a in range(1, q))

    @staticmethod
    def binary(a, b):
        return a ^ b

    @staticmethod
    def gf4_mul(a, b):
        raw = (b if a & 1 else 0) ^ ((b << 1) if a & 2 else 0)
        return raw ^ (7 if raw & 4 else 0)

    def dot(self, x, y):
        result = 0
        for a, b in zip(x, y, strict=True):
            result = self.add(result, self.mul(a, b))
        return result

    def span(self, rows, n):
        vectors = {(0,) * n}
        for row in rows:
            vectors = {
                tuple(self.add(b, self.mul(a, c)) for b, c in zip(old, row, strict=True))
                for old in vectors for a in range(self.q)
            }
        return frozenset(vectors)

    def bases(self, n, k):
        """Exactly one basis per k-space."""
        for pivots in combinations(range(n), k):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, n) if j not in pivots]
            for choices in product(range(self.q), repeat=len(free)):
                rows = [[int(j == p) for j in range(n)] for p in pivots]
                for (i, j), value in zip(free, choices, strict=True):
                    rows[i][j] = value
                yield rows

    def subspaces(self, block, k):
        basis = []
        generated = self.span([], len(next(iter(block))))
        for v in sorted(block):
            if v not in generated:
                basis.append(v)
                generated = self.span(basis, len(v))
        assert generated == block
        for small in self.bases(len(basis), k):
            rows = [tuple(self.dot(coeff, col) for col in zip(*basis)) for coeff in small]
            yield self.span(rows, len(next(iter(block))))

    def balanced(self, weights, r):
        for s in range(r):
            tests = Counter()
            for block, coefficient in weights.items():
                for flat in self.subspaces(block, s):
                    tests[flat] += coefficient
            assert not any(tests.values())


def generators(field, r):
    q = field.q
    blocks = {}
    count = 0
    for basis in field.bases(2 * r, r):
        count += 1
        if any(field.dot(v[:r], v[r:]) for v in basis):
            continue
        block = field.span(basis, 2 * r)
        if any(field.dot(v[:r], v[r:]) for v in block):
            continue
        size = sum(not any(v[r:]) for v in block)
        j = r - next(i for i in range(r + 1) if size == q**i)
        assert block not in blocks
        blocks[block] = (-1)**j
    assert count == gaussian(2 * r, r, q)
    assert len(blocks) == prod(1 + q**i for i in range(r))
    print(f"q={q}, r={r}: {count} ambient flats, {len(blocks)} generators")
    return blocks


def test_slices(field, r):
    q = field.q
    blocks = generators(field, r)
    for u in range(r + 1):
        sliced = Counter()
        for block, sign in blocks.items():
            sliced[frozenset(v for v in block if not any(v[r + u:]))] += sign
        assert sum(map(abs, sliced.values())) == len(blocks)
        field.balanced(sliced, r)
        by_intersection = Counter()
        hist = [0] * (r + 1)
        for block, value in sliced.items():
            intersection = frozenset(v[:r] for v in block if not any(v[r:]))
            j = r - next(i for i in range(r + 1) if len(intersection) == q**i)
            annihilator = [a for a in product(range(q), repeat=u)
                           if all(field.dot(a, x[:u]) == 0 for x in intersection)]
            b = next(i for i in range(u + 1) if len(annihilator) == q**i)
            assert len(block) == q**(r - j + b)
            assert value == (-1)**j * q**comb(j - b, 2)
            hist[r - j + b] += 1
            by_intersection[intersection] += abs(value)
        assert len(by_intersection) == sum(gaussian(r, i, q) for i in range(r + 1))
        for intersection, mass in by_intersection.items():
            j = r - next(i for i in range(r + 1) if len(intersection) == q**i)
            assert mass == q**comb(j, 2)
        if (q, r) == (2, 3):
            assert hist == [[1, 7, 7, 1], [0, 8, 12, 2],
                            [0, 0, 24, 6], [0, 0, 0, 30]][u]
        print(f"  dim U={u}: {hist} distinct by dimension, total {sum(hist)}")
    return blocks


def test_projection(blocks):
    """A core of dimension one, d=4, r=3, v=8. Try every uncovered point."""
    def add(x, y):
        return tuple(a ^ b for a, b in zip(x, y, strict=True))

    lifted = {frozenset((a, *v, 0) for v in block for a in (0, 1)): c
              for block, c in blocks.items()}
    field = Space(2)
    field.balanced(lifted, 3)
    assert len(set.intersection(*map(set, lifted))) == 2
    covered = frozenset.union(*lifted.keys())
    uncovered = set(product(range(2), repeat=8)) - covered
    assert len(covered) - 1 <= (1 + 2**2) * points(4, 2)
    for block in lifted:
        exteriors = {frozenset(add(v, p) for v in block) for p in uncovered}
        assert min(len(coset & covered) for coset in exteriors) < 2**3
    outcomes = Counter()
    for p in uncovered:
        projected = Counter()
        for block, c in lifted.items():
            projected[frozenset(min(v, add(v, p)) for v in block)] += c
        assert all(len(block) == 16 for block in projected)
        if p[-1]:
            assert len(projected) == len(lifted)
            outcomes["injective"] += 1
        else:
            assert not any(projected.values())
            outcomes["cancelled"] += 1
    assert outcomes == {"injective": 128, "cancelled": 56}
    print(f"lift d=4 r=3 v=8: {len(uncovered)} uncovered centers, "
          f"{outcomes['injective']} injective, {outcomes['cancelled']} vanish")


def test_additive(blocks):
    """Lift to (Z/4)^4 x Z/3. This is a mixed-prime, higher-exponent group."""
    base = list(product(range(4), repeat=4))
    lifted = {frozenset(v + (a,) for v in base if tuple(b % 2 for b in v) in block
                        for a in range(3)): c for block, c in blocks.items()}
    assert all(len(x) == 192 for x in lifted)
    assert len(set.intersection(*map(set, lifted))) == 48
    assert all(sum(c for block, c in lifted.items() if v + (a,) in block) == 0
               for v in base for a in range(3))
    print("additive lift: 768 elements, 6 blocks of size 192, core of order 48")


def test_matrix_ring(blocks):
    """Each element of six copies of the natural module is a 2 by 6 matrix."""
    tests = Counter()
    for block, sign in blocks.items():
        for matrix in product(block, repeat=2):
            tests[matrix] += sign
    assert not any(tests.values())
    assert len(blocks) == 30
    print(f"M2(F2): {len(tests)} matrices covered, all single-element tests balance")


if __name__ == "__main__":
    test_additive(test_slices(Space(2), 2))
    binary = test_slices(Space(2), 3)
    test_projection(binary)
    test_matrix_ring(binary)
    test_slices(Space(3), 3)
    test_slices(Space(4), 2)
