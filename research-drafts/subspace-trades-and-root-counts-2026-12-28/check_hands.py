"""Exhaust all triples of perfect matchings with at most 12 vertices, no bipartite restriction."""
from functools import cache
from itertools import product
from collections import defaultdict, Counter
from math import factorial, prod


def partitions(n, m=1):
    if not n:
        yield ()
    for i in range(m, n + 1):
        for t in partitions(n - i, i):
            yield ((i,) + t)


def pairs(rest):
    if not rest:
        yield ()
    for i in range(1, len(rest)):
        for t in pairs(rest[1:i] + rest[i + 1:]):
            yield (((rest[0], rest[i]),) + t)


def invol(P):
    v = [0] * (2 * len(P))
    for a, b in P:
        v[a], v[b] = (b, a)
    return tuple(v)


def canonical(M):

    def bfs(x):
        index = {x: 0}
        order = [x]
        code = []
        for v in order:
            for h in M:
                y = h[v]
                if y not in index:
                    index[y] = len(order)
                    order.append(y)
                code.append(index[y])
        return (order, bytes(code))
    aut = 1
    remaining = set(range(len(M[0])))
    codes = []
    while remaining:
        comp, _ = bfs(min(remaining))
        remaining.difference_update(comp)
        words = [bfs(x)[1] for x in comp]
        aut *= words.count(min(words))
        codes.append(min(words))
    return tuple(sorted(codes)), aut * prod(factorial(k) for k in Counter(codes).values())


def cycle_indices(part):
    a = 0
    for k in part:
        yield tuple(range(a, a + 2 * k))
        a += 2 * k


def multiply(A, B):
    assert len(A[0]) == len(B)
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*B))
                 for row in A)


def transpose(A):
    return tuple(zip(*A))


# Integral arrays realized by CRT.
X = (((2, 1, 5, 4, 4), (3, 2, 9, 2, 7), (1, 1, 2, 4, 4)), ((9, 1, 9, 4, 9), (7, 4, 8, 5, 1), (3, 7, 6, 5, 3)))
Y = X + (((1, 2, 0, 1, 3), (2, 1, 8, 3, 5), (4, 6, 7, 1, 2)),)


def model(X):

    @cache
    def mat(word):
        if len(word) == 1:
            return X[word[0]]
        return multiply(mat(word[:-1]), X[word[-1]] if len(word) % 2 else transpose(X[word[-1]]))

    @cache
    def weights(word):
        return sum((mat(word)[i][i] for i in range(len(X[0]))))

    def value(P, cycles):
        pos = [0] * (2 * len(P))
        for j, (a, b) in enumerate(P):
            pos[a] = pos[b] = j
        parts = [[pos[v] for v in c] for c in cycles]
        ans = 0
        for labels in product(range(len(X)), repeat=len(P)):
            x = 1
            for part in parts:
                x *= weights(tuple((labels[j] for j in part)))
            ans += x
        return ans
    return value


def neighbors(P, cycles):
    r = invol([(c[i], c[i + 1]) for c in cycles for i in range(0, len(c), 2)])
    q = invol([(c[i], c[i - 1]) for c in cycles for i in range(0, len(c), 2)])
    return invol(P), q, r


def graph(P, cycles):
    return canonical(neighbors(P, cycles))[0]


def verify_hexagons():

    def canonical_word(w):
        return min((t[k:] + t[:k] for t in (w, w[::-1]) for k in (0, 2, 4)))
    for Q in pairs((1, 2, 3, 5)):

        def orbit_counts(i, j):
            out = Counter()
            for a, b in product(range(2), repeat=2):
                w = [i, None, None, None, j, None]
                for (u, v), c in zip(Q, (a, b)):
                    w[u] = w[v] = c
                out[canonical_word(tuple(w))] += 1
            return out
        assert orbit_counts(0, 1) == orbit_counts(1, 0)
        print(Q, *sorted("".join(map(str, w)) for w in orbit_counts(0, 1).elements()))
    switches = set()
    for part in partitions(3):
        cycles = list(cycle_indices((3,) + part))
        for Q in pairs((1, 2, 3, 5)):
            for M in pairs(tuple(range(6, 12))):
                for k, (x, y) in enumerate(M):
                    P = Q + M[:k] + M[k + 1:]
                    a = graph(P + ((0, x), (4, y)), cycles)
                    b = graph(P + ((0, y), (4, x)), cycles)
                    if a != b:
                        switches.add(frozenset((a, b)))
    return switches


def main():
    switches = verify_hexagons()
    assert len(switches) == 15
    small, large = (model(X), model(Y))
    for n in range(1, 7):
        results = defaultdict(set)
        checked = labeled = 0
        seen = {}
        for part in partitions(n):
            cycles = list(cycle_indices(part))
            for P in pairs(tuple(range(2 * n))):
                checked += 1
                key, aut = canonical(neighbors(P, cycles))
                if key in seen:
                    continue
                labeled += factorial(2*n) // aut
                seen[key] = (P, cycles)
                results[small(P, cycles)].add(key)
        # Compare orbit mass with all ordered triples on labeled vertices.
        assert labeled == prod(range(1, 2*n, 2))**3
        assert len(seen) == (1, 5, 16, 86, 448, 3580)[n - 1]
        collisions = {frozenset(g) for g in results.values() if len(g) > 1}
        assert collisions == (switches if n == 6 else set())
        for group in collisions:
            assert len({large(*seen[key]) for key in group}) == 2
        print('rank', 2 * n, 'labeled trials', checked, 'types', len(seen), 'probe values', len(results), 'hexagon pairs', len(collisions))


POINTS = ((0, 0), (10, 0), (0, 15), (21, 21))


def direct(neighbors):
    """A second method. Test actual ordered pairs on edges, no tensor algebra."""
    n = len(neighbors[0])
    rows = [[tuple(v % p for v in t) for t in POINTS] for p in (2, 3, 5)]
    assignment = [None] * n

    def visit(x):
        if x == n:
            return 1
        total = 0
        for i in range(len(POINTS)):
            if all(h[x] >= x or r[assignment[h[x]]] == r[i]
                   for h, r in zip(neighbors, rows)):
                assignment[x] = i
                total += visit(x + 1)
        return total
    return visit(0)


def four_points():
    # 84 x^2 - 74 xy + 105 y^2 >= 47 (x^2+y^2). The linear part has norm < 1800.
    assert 840**2 + 1575**2 < 1800**2 and 1800 < 39*47
    zeros = {(x, y) for x, y in product(range(-39, 40), repeat=2)
             if 84*x*(x-10) + 105*y*(y-15) == 74*x*y}
    assert zeros == set(POINTS)
    print('integral conic', sorted(zeros))
    rings = list(cycle_indices((3, 3)))
    internal = ((1, 5), (2, 3), (7, 11), (8, 9))
    answers = [direct(neighbors(internal + links, rings))
               for links in (((0, 6), (4, 10)), ((0, 10), (4, 6)))]
    assert answers == [535, 534]
    print('rank 12 direct', *answers)
    # A doubled edge S, then three squares. Switch q and r in just one square.
    rings = list(cycle_indices((1, 2, 2, 2)))
    p = ((1, 2), (4, 5), (3, 6), (8, 9), (7, 10), (12, 13), (11, 0))
    answers = []
    for index in (2, 3):
        reoriented = rings.copy()
        c = rings[index]
        reoriented[index] = c[1:] + c[:1]
        answers.append(direct(neighbors(p, reoriented)))
    assert answers == [1584, 1587]
    print('rank 14 direct', *answers)


def word_matrix(*letters):
    value = letters[0]
    for letter in letters[1:]:
        value = multiply(value, letter)
    return value


def trace(a):
    assert len(a) == len(a[0])
    return sum(row[i] for i, row in enumerate(a))


def calculus(x):
    d = len(x)

    def weight(slices, indices):
        return trace(word_matrix(*(slices[i] if k % 2 == 0 else transpose(slices[i])
                                   for k, i in enumerate(indices))))

    def matrix(f):
        return tuple(tuple(f(i, j) for j in range(d)) for i in range(d))

    def square(c, slices):
        return matrix(lambda i, j: sum(c[k][l] * weight(slices, (i, j, k, l))
                                       for k, l in product(range(d), repeat=2)))
    eye = matrix(lambda i, j: int(i == j))
    c = matrix(lambda i, j: sum(weight(x, (i, k, l, j, k, l))
                                for k, l in product(range(d), repeat=2)))
    s = matrix(lambda i, j: weight(x, (i, j)))
    other = tuple(map(transpose, x))
    return s, square(eye, x), square(eye, other), c, square(c, x), square(c, other)


def witnesses():
    x = (((1, 0), (1, 0)), ((1, 0), (0, 0)), ((0, 1), (0, 0)))
    s, t, u, c, f, h = calculus(x)
    a, b = multiply(f, transpose(c)), multiply(h, transpose(c))
    for name, m in zip('STUCFHAB', (s, t, u, c, f, h, a, b)):
        print(name, *m)
        assert m[0][2] == m[1][2] == m[2][0] == m[2][1] == 0
    assert [trace(word_matrix(s, t, u, t)), trace(word_matrix(s, t, t, u))] == [1584, 1587]
    assert a == ((1618, 1000, 0), (1008, 623, 0), (0, 0, 35))
    assert b == ((1598, 987, 0), (987, 611, 0), (0, 0, 1))
    root = ((3, 2, 0), (2, 1, 0), (0, 0, 1))
    assert multiply(root, root) == c
    assert all(100*a[0][j] < 161*a[1][j] for j in (0, 1))
    assert all(100*b[0][j] > 161*b[1][j] for j in (0, 1))
    y = (((1, 1), (1, 0)),) + x[1:]
    s, t, u, *_ = calculus(y)
    b = multiply(t, u)
    letters = [s, s, b, s, b, b]
    values = [trace(word_matrix(*word)) for word in (letters, letters[::-1])]
    assert values == [343091191, 343090944]
    print('rank 30 reversal', *values)


if __name__ == '__main__':
    four_points()
    witnesses()
    main()
