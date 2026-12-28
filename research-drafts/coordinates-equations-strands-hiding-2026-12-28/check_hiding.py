"""Finite exact checks for What Must Survive Hiding?

Run leancap-run python3 -B check_hiding.py. No zero data are assumed.
The finite blocks test the algebra. The compact realization and erasure
statement used in the paper are analytic inputs.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from random import Random


def subsets(seq):
    for size in range(len(seq) + 1):
        yield from combinations(seq, size)


def elementary(seq, k):
    return sum(map(prod, combinations(seq, k)))


def scale(a, x):
    return tuple(a * u for u in x)


def cycles(w, edge, times, trace):
    """Euler polynomial by summing directed cycles on vertex subsets.

    Keys in edge contain both directions. Packet entries are integers.
    """
    @lru_cache(None)
    def chains(S, last):
        # Products along all Hamiltonian paths from min(S) to last.
        start = S[0]
        if len(S) == 2:
            return edge.get((start, last))
        sub = tuple(i for i in S if i != last)
        total = None
        for i in sub[1:]:
            if (i, last) in edge:
                x = chains(sub, i)
                if x is not None:
                    y = times(x, edge[i, last])
                    total = y if total is None else tuple(a + b for a, b in zip(total, y))
        return total

    @lru_cache(None)
    def cycle(S):
        if len(S) == 1:
            return w[S[0]]
        total = 0
        for j in S[1:]:
            if (j, S[0]) in edge:
                x = chains(S, j)
                if x is not None:
                    total -= trace(times(x, edge[j, S[0]]))
        return total

    @lru_cache(None)
    def z(S):
        if not S:
            return 1
        return sum(cycle((S[0],) + T) * z(tuple(i for i in S[1:] if i not in T))
                   for T in subsets(S[1:]))

    return z


def mm(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def mt(x):
    a, b, c, d = x
    return a, c, b, d


def matrix_z(w, edge):
    return cycles(w, edge, mm, lambda x: x[0] + x[3])


def paths(S):
    """Choose unused vertices and unordered systems of unoriented paths."""
    if not S:
        yield (), ()
        return
    for rest, family in paths(S[1:]):
        yield (S[0],) + rest, family
    for T in subsets(S[1:]):
        for path in permutations((S[0],) + T):
            if path[0] > path[-1]:
                continue
            for rest, family in paths(tuple(i for i in S[1:] if i not in T)):
                yield rest, (path,) + family


def compressed(H, w, edge, family):
    """Compute the numerator of K by independent +/- evaluations."""
    base = {e: x for e, x in edge.items() if any(i in H for i in e)}
    V = tuple(sorted({i for p in family for i in (p[0], p[-1])}))
    D = {}
    for p in family:
        if len(p) > 1:
            x = edge[p[:2]]
            for j in range(2, len(p)):
                x = mm(x, edge[p[j-1:j+1]])
            D[p[0], p[-1]] = x
    total = 0
    for signs in product((-1, 1), repeat=len(D)):
        pairs = base.copy()
        for a, ((i, j), x) in zip(signs, D.items()):
            pairs[i, j] = scale(a, x)
            pairs[j, i] = scale(a, mt(x))
        total += prod(signs) * matrix_z(w | dict.fromkeys(V, 0), pairs)(H + V)
    assert total % (2**len(D)) == 0
    assert len(family) <= len(H) or total == 0
    return total // (2**len(D))


def check_paths():
    random = Random(2783)
    comparisons = 0
    for s in (1, 2, 3):
        H, B = tuple(range(s)), tuple(range(s, s + 5))
        w = {i: 13 + i if i in H else random.randint(-5, 5) for i in H + B}
        edge = {}
        for i, j in combinations(H + B, 2):
            x = tuple(random.randint(-2, 2) for _ in range(4))
            edge[i, j], edge[j, i] = x, mt(x)
        z = matrix_z(w, edge)
        assert z(H)
        for S in subsets(B):
            value = sum(z(rest) * compressed(H, w, edge, family)
                        for rest, family in paths(S))
            assert value == z(H + S)
            comparisons += 1
    print("Noncommuting 2 by 2 packets, all path expansions checked", comparisons)

def check_rotation(s):
    # T^2 = kT - 1, with T = i or exp(pi*i/3).
    k, power = {1: (0, 2), 2: (0, 1), 3: (1, 1)}[s]

    def times(x, y):
        t, a, b = x
        u, c, d = y
        return t*u, a*c - b*d, a*d + b*c + k*b*d

    def star(x):
        t, a, b = x
        return t, a + b*k, -b

    def trace(x):
        t, a, b = x
        return t + 4*a + 2*k*b  # trivial block and 4 copies of one complex reading

    def pulse(exponent):
        x = (3, 1, 0)
        for _ in range(power * exponent):
            x = times(x, (1, 0, 1))
        return x

    H = tuple(range(s))
    L, R = tuple(range(s, 2*s)), tuple(range(2*s, 3*s))
    B = L + R
    w = dict.fromkeys(H, 1) | {i: 3*i-5 for i in B}
    for matching in (False, True):
        tables = []
        for phase in range(2):
            edge = {}
            for h, i in product(H, B):
                edge[h, i] = star(pulse(0 if i in L else 2*h + phase))
            if matching:
                for i, j in zip(L, R):
                    edge[i, j] = pulse(0)
            else:
                for i, j in combinations(B, 2):
                    edge[i, j] = (i-j, 2*i-j, i+j)
            edge.update({(j, i): star(x) for (i, j), x in edge.items()})
            tables.append(cycles(w, edge, times, trace))
        for S in subsets(B):
            gap = tables[0](H + S) - tables[1](H + S)
            if len(S) < len(B):
                assert gap == 0
            elif matching:
                assert gap == -4 * factorial(s)**2 * elementary([1]*4, s)
                print(f"Rotation s={s}, proper tests {2*(2**(2*s)-1)}, full gap {gap}")


def pointwise(x, y):
    return tuple(a*b for a, b in zip(x, y))


def check_pulses():
    random = Random(7766)
    U = (1, -2, 2, -3, 4)
    lam = [a*a for a in U]
    for s in range(1, 6):
        H, B = tuple(range(s)), tuple(range(s, 2*s))
        w = dict.fromkeys(H, 1) | dict.fromkeys(B, 0)
        edge = {}
        for h, i in product(H, B):
            edge[h, i] = edge[i, h] = scale(h+1, U)
        z = cycles(w, edge, pointwise, sum)
        for l in range(s + 1):
            e = elementary([(h+1)**2 for h in H], l)
            assert z(H + B[:l]) == (-1)**l * factorial(l)**2 * e * elementary(lam, l)
    print("Alternating readings with 1 through 5 hidden axes agree")

    # The triple pair, using squared amplitudes directly by multilinearity
    # in the TWO incident half-edges. Weights on outgoing edges absorb
    # both square roots in every cycle with that vertex.
    H, B = (0, 1, 2), (3, 4, 5)
    trials = 0
    for _ in range(10):
        w = dict.fromkeys(H, 1) | {i: random.randint(-10, 10) for i in B}
        edge = {}
        for i, j in combinations(B, 2):
            edge[i, j] = edge[j, i] = tuple(random.randint(-2, 2) for _ in U)
        tables = []
        for a in ((0, 3, 3), (1, 1, 4)):
            x = edge.copy()
            for h, i in product(H, B):
                x[h, i], x[i, h] = scale(a[h], U), U
            tables.append(cycles(w, x, pointwise, sum))
        for S in subsets(B):
            gap = tables[0](H + S) - tables[1](H + S)
            assert gap == (144 * elementary(lam, 3) if S == B else 0)
            trials += 1
    print("Triple example, direct probe comparisons", trials)


def check_levels():
    from sympy import Matrix, Symbol, eye
    x = Symbol("x")
    p, q = 2, x-2
    for m in range(2, 14):
        p, q = q, ((x-2)*q - p).expand()
        for sign in (1, -1):
            P = Matrix.zeros(m)
            for i in range(m - 1):
                P[i, i+1] = 1
            P[m-1, 0] = sign
            C = eye(m) + P
            assert (C.T*C).charpoly(x).as_expr() == q - 2*sign
    print("Gram determinants at both Chebyshev levels through degree 13")


if __name__ == "__main__":
    check_paths()
    check_pulses()
    for count in (1, 2, 3):
        check_rotation(count)
    check_levels()
