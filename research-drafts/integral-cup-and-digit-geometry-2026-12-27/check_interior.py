"""Exact finite checks for An End at the Boundary, Two in the Interior.

The finite integer interval graphs may have cycles, so we use them to
test contraction, local transport and stops, not to infer the number of
ends. Uses the independent finite pruning routine in check_turns.py.
"""

from itertools import combinations, product
from collections import Counter
from check_turns import add, core


def cuts(h, q, b):
    return h-q*(h >= b)


def marks(x, i, t):
    labels = tuple(j for j in range(len(x)) if j != i)
    for a in range(len(labels)):
        for I in combinations(labels, a):
            yield I, t+sum(x[j] for j in I)


def collide(x, y, t, lower):
    q = sum(x)-x[0]
    X = x[0]
    B = range(1, len(x))
    for a in range(1, len(x)):
        for I in combinations(B, a):
            s = sum(x[j] for j in I)
            if (s > t if lower else s >= X-t):
                assert a >= 2
                center = t-s+X if lower else t+s-X
                assert 0 <= center < X
                check = set()
                for j in I:
                    if lower:
                        J = {k for k in B if k not in I or k == j}
                    else:
                        J = set(I)-{j}
                    h = t+sum(x[k] for k in J)
                    h = cuts(h, q, q if lower else X)
                    assert 0 <= h < X
                    assert (center-h if lower else h-center) == sum(y)-y[j]
                    check.add(tuple(sorted(J)))
                assert len(check) == a
                assert len({len(J) for J in check}) == 1
                return
    raise AssertionError("missing collision")


def check(x, y, z, r, tally):
    # Two successive pivots 0 then r, possibly 0 again.
    q = sum(x)-x[0]
    Q = sum(y)-y[r]
    X, W = x[0], y[0]
    assert sum(y) == X and X > q
    assert sum(z) == y[r] and y[r] > Q
    C, D, E = [core(w) for w in (x, y, z)]
    for i in range(len(x)):
        for t in range(x[i]):
            if i != 0:
                rule = "other"
                b, i1, t1 = q, i, t
            elif t >= q:
                rule = "down"
                b, i1, t1 = q, i, t-q
            elif t < W:
                rule = "stay"
                b, i1, t1 = X, i, t
            elif t < Q or t >= y[r]:
                lower = t >= y[r]
                assert not C[i][t]
                collide(x, y, t, lower)
                tally["lower leaf" if lower else "upper leaf"] += 1
                tally["edge checks"] += 1
                continue
            else:
                assert r != 0 and Q <= t < y[r]
                rule = "switch"
                b, i1, t1 = q, r, t-Q
                assert C[i][t] == C[r][t] == D[r][t]
            tally[rule] += 1
            tally["edge checks"] += 1
            switch = rule == "switch"
            after = z if switch else y
            assert C[i][t] == (E if switch else D)[i1][t1]
            for I, h in marks(x, i, t):
                u = cuts(h, q, b)
                if switch:
                    u = cuts(u, Q, t)
                    I = tuple(0 if j == r else j for j in I)
                assert i1 not in I and len(set(I)) == len(I)
                assert u == t1+sum(after[j] for j in I)
                assert 0 <= u < sum(after)
                tally["proper marks"] += 1


def test():
    tally = Counter()
    for d in range(3, 7):
        for tail in product(range(1, 4), repeat=d):
            for r in (0, 1):
                z = list(tail)
                y = add(z, r, 1)
                x = add(y, 0, 1)
                check(x, y, z, r, tally)
                tally["length triples"] += 1
    print("dimensions 3 through 6")
    for k in sorted(tally):
        print(k, tally[k])
    assert tally["switch"] and tally["lower leaf"] and tally["upper leaf"]


if __name__ == "__main__":
    assert __debug__
    test()
