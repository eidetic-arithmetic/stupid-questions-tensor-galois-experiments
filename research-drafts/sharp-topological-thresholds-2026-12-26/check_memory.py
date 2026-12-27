"""Test the memory filtration against the original square boundaries.

Run with check_corners.py and check_suspension.py alongside. Requires SymPy.
"""
from collections import Counter
from itertools import combinations

from check_corners import stats


def dimensions(b, M):
    """Compute ranks of d and d modulo functions constant in each M-block."""
    cols, diffs = [], []
    for i, j in combinations(range(len(b)), 2):
        x, y = b[i], b[j]
        for z in range(M*x*y):
            c = Counter()
            c[i, z % (M*x)] += 1
            c[j, z//x] += 1
            c[j, z % (M*y)] -= 1
            c[i, z//y] -= 1
            cols.append(c)
            if z % M:
                diff = c.copy()
                diff.subtract(start)
                diffs.append(diff)
            else:
                start = c
    # A descended boundary is automatically closed, by injectivity on cubes.
    _, r, torsion = stats(cols)
    _, r_diff, rel_torsion = stats(diffs)
    assert not rel_torsion, (b, M, rel_torsion)
    return r, r_diff, torsion


def window(b, resolutions, expected):
    r0, _, tor0 = dimensions(b, 1)
    got = []
    for M in resolutions:
        r, r_diff, tor = dimensions(b, M)
        assert tor == tor0, (b, M, tor0, tor)
        got.append(r-r_diff-r0)
    print(f"  {b} at {resolutions} gives {got}")
    assert got == expected, (got, expected)


def powers(b, ks, s):
    result, cutoff = 0, min(ks)*s
    for j in range(2, sum(ks)+1):
        unseen = set(range(1, j))
        total = hit = 0
        while unseen:
            queue = [unseen.pop()]
            for z in queue:
                for k in ks:
                    for w in (z+k, z-k):
                        if w in unseen:
                            queue.append(w)
                            unseen.remove(w)
            total += 1
            hit += max(queue) > cutoff
        result += (b-1)**2*b**(j-2)*(total-max(1, hit))
    return result


def table(p, L, b):
    M = p**L

    def step(t, i, a):
        cost, w, c = 0, t, a
        for _ in range(1 if not i else L):
            c, e = divmod(c, p)
            cost += w*e
            w = (w+M*e)//p
        return (t+M*a)//b[i], cost % (M+1)

    def read(t, i, j, n):
        u, x = step(t, i, n % b[i])
        v, y = step(u, j, n//b[i])
        return v, (x+y) % (M+1)

    count = 0
    for i, j in combinations(range(3), 2):
        for n in range(b[i]*b[j]):
            seen = set()
            for t in range(M):
                v, x = read(t, i, j, n)
                w, y = read(t, j, i, n)
                assert v == w == (t+M*n)//(b[i]*b[j])
                seen.add((x-y) % (M+1))
                count += 1
            assert len(seen) == 1
    # The difference of the charges on 10...0 and 00...0 detects every t.
    assert {step(t, 0, 1)[1]-step(t, 0, 0)[1] for t in range(M)} == set(range(M))
    return count


if __name__ == "__main__":
    assert __debug__
    print("Window dimensions from integral square matrices")
    count = 0
    for p, q, u, stop in ((2, 3, 5, 4), (3, 2, 5, 2), (5, 2, 3, 1)):
        for L in range(1, stop+1):
            b = (p, q*p**L, u*p**L)
            levels = [p**s for s in range(1, L+1)]
            window(b, levels, [(p-1)*(x-1) for x in levels])
            count += table(p, L, b)
    print(f"  ta/(M+1) on {count} squares with specified starts, all end states and charges agree")
    print("Other resolutions, including primes absent from the list")
    for b, ms, dims in [
        ((2, 3), [2, 3, 5, 6, 10], [0]*5),
        ((2, 6), [2, 3, 5, 6, 10], [1, 0, 0, 1, 1]),
        ((3, 15), [2, 3, 6, 9], [0, 4, 4, 4]),
        ((2, 12, 20), [2, 4, 5, 6, 12], [1, 3, 0, 1, 3]),
        ((4, 6, 10), [2, 4, 6], [1, 1, 1]),
    ]:
        window(b, ms, dims)
    print("Powers of one base, with arbitrary step lengths")
    for b, ks in [(2, (1, 1)), (2, (2, 3)), (2, (3, 4)),
                  (2, (2, 2, 3)), (2, (2, 3, 3)), (2, (2, 5)),
                  (3, (2, 3)), (4, (1, 2, 2)), (6, (1, 1))]:
        ss = range(1, min(3, sum(ks)//min(ks))+1)
        window(tuple(b**k for k in ks), [b**(min(ks)*s) for s in ss],
               [powers(b, ks, s) for s in ss])
    print("All comparisons passed. Every block-difference matrix has only unit nonzero Smith entries.")
