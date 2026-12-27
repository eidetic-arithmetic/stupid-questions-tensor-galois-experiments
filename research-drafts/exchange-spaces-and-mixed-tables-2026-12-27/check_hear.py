"""Independent exact integer checks of Hear.tex. Python standard library."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, prod


def subset_sums(k):
    return [[sum(Q) for Q in combinations(k, j)] for j in range(len(k)+1)]


def degrees(k):
    counts = []
    out = []
    for w in range(min(k)+max(k)+1):
        parent = list(range(w+1))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        cycles = 0
        for a in k:
            for i in range(w-a+1):
                x, y = find(i), find(i+a)
                if x == y:
                    cycles += 1
                else:
                    parent[x] = y
        num = cycles-2*(counts[-1] if w else 0)+(counts[-2] if w >= 2 else 0)
        assert num >= 0
        out += [w]*num
        counts.append(cycles)
    assert len(out) == len(k)-1 and sum(out) == sum(k)-1
    return tuple(out)


def formula(b, k, d):
    r = len(k)
    ans = [comb(r, q) if q <= r else 0 for q in range(r+2)]
    for j, widths in enumerate(subset_sums(d)):
        m = sum(b**(w+1) for w in widths)
        ans[j+1] += m
        ans[j+2] += m
    for j, widths in enumerate(subset_sums(k)):
        ans[j+1] -= sum(b**w for w in widths)
    assert ans[-1] == 0 and ans[-2] > 0 and min(ans) == 0
    assert ans[1] == b+r-1
    assert sum((-1)**j*x for j, x in enumerate(ans)) == prod(1-b**a for a in k)
    return tuple(ans[:-1])


def reduce_columns(columns):
    """Integral column operations. Require all nonzero Smith entries to be 1."""
    pivots = {}
    residual = []
    for vec in columns:
        while vec:
            key = next((x for x in vec if x in pivots), None)
            if key is None:
                unit = next((x for x in vec if abs(vec[x]) == 1), None)
                if unit is None:
                    residual.append(vec)
                else:
                    pivots[unit] = vec
                break
            row = pivots[key]
            factor = vec[key]*row[key]
            for u, x in row.items():
                new = vec.get(u, 0)-factor*x
                if new:
                    vec[u] = new
                else:
                    vec.pop(u, None)
    if not residual:
        return len(pivots)
    # Reduce any earlier nonunit columns by the later unit pivots.
    assert pivots
    for vec in residual:
        for key, row in pivots.items():
            if key not in vec:
                continue
            factor = vec[key]*row[key]
            for u, x in row.items():
                new = vec.get(u, 0)-factor*x
                if new:
                    vec[u] = new
                else:
                    vec.pop(u, None)
    return len(pivots)+reduce_columns(residual)


def actual(k, *, b=None, w=None):
    """Build original digit matrices or strip matrices; no Koszul shortcut."""
    assert (b is None) != (w is None)
    size, ranks = [], [0]
    for q in range(len(k)+1):
        cols = []
        for S in combinations(range(len(k)), q):
            s = sum(k[i] for i in S)
            for n in range(b**s if b else w-s+1):
                v = Counter()
                for j, i in enumerate(S):
                    T = S[:j]+S[j+1:]
                    if b:
                        up, low = n//b**k[i], n % b**(s-k[i])
                    else:
                        up, low = n+k[i], n
                    v[T, up] += (-1)**j
                    v[T, low] -= (-1)**j
                cols.append({u: x for u, x in v.items() if x})
        size.append(len(cols))
        ranks.append(reduce_columns(cols))
    return tuple(x-u-v for x, u, v in zip(size, ranks[1:], ranks[2:]+[0]))


def strip(k, d, w):
    K, D = subset_sums(k), subset_sums(d)

    def h(subsets, j):
        if j >= len(subsets):
            return 0
        return sum(max(0, w+1-s) for s in subsets[j])

    return tuple(h(D, j)+h(D, j+1)-h(K, j+1) for j in range(len(k)+1))


if __name__ == "__main__":
    assert __debug__
    for sample in [(1, 1, 6), (2, 2, 3)]:
        deg = degrees(sample)
        betti = formula(2, sample, deg)
        assert actual(sample, b=2) == betti
        print(f"b=2, lengths {sample}, degrees {deg}, Betti {betti}")
    matrices = strips = 0
    for r in range(1, 6):
        for lengths in combinations_with_replacement(range(1, 6), r):
            if gcd(*lengths) != 1:
                continue
            deg = degrees(lengths)
            for width in range(sum(lengths)+1):
                assert actual(lengths, w=width) == strip(lengths, deg, width)
                strips += 1
            for base in (2, 3, 4, 5, 6, 7):
                if base**sum(lengths) <= 1024:
                    assert actual(lengths, b=base) == formula(base, lengths, deg)
                    matrices += 1
    print(f"Direct integral comparisons: {matrices} digit spaces and {strips} strips")
    print("Every nonzero Smith factor in these comparisons is one")
    seen, euler = set(), set()
    for r in range(1, 7):
        for lengths in combinations_with_replacement(range(1, 11), r):
            if gcd(*lengths) != 1:
                continue
            deg = degrees(lengths)
            for base in (2, 3, 4, 5, 7, 8):
                P = formula(base, lengths, deg)
                assert P not in seen
                seen.add(P)
                euler.add((base, r, prod(base**x-1 for x in lengths)))
    print(f"{len(seen)} distinct polynomials; {len(euler)} distinct (base, r, Euler) triples")
    print("All checks passed")
