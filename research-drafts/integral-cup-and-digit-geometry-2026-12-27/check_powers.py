"""Exact finite checks for Powers.tex. Python 3.10+, standard library."""
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm

from check_hear import degrees


def heights(b, k):
    return [1+(b-1)*b**d for d in degrees(k)]


def binary_rank(rows):
    pivots = {}
    for terms in rows:
        v = 0
        for x, _ in terms:
            v ^= 1 << x
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def rank(rows, p):
    if p == 2:
        return binary_rank(rows)
    pivots = {}
    for terms in rows:
        v = {}
        for x, a in terms:
            v[x] = (v.get(x, 0)+a) % p
        v = {x: a for x, a in v.items() if a}
        while v:
            i = max(v)
            if i not in pivots:
                pivots[i] = {x: a*pow(v[i], -1, p) % p for x, a in v.items()}
                break
            factor = v[i]
            for x, a in pivots[i].items():
                t = (v.get(x, 0)-a*factor) % p
                if t:
                    v[x] = t
                else:
                    v.pop(x, None)
    return len(pivots)


def check_dimension(b, k, p):
    """Raw pair and triple equations, using all digit suffixes.

    Variables A are pair-table entries and F are the window costs.
    dim im(A modulo coboundaries) = rank[A F] - rank[F].
    Subtract the rank on triples to impose the braid equation.
    """
    r = len(k)
    pairs = list(combinations(range(r), 2))
    m = sum(k)
    table, start, total = {}, [], 0
    for i, j in pairs:
        table[i, j] = total
        total += b**(k[i]+k[j])
    for a in k:
        start.append(total)
        total += b**(m+a)

    def rows(augment):
        for i, j in pairs:
            si, sj = b**k[i], b**k[j]
            wi, wj = b**m*si, b**m*sj
            for n in range(wi*sj):
                terms = [(start[i]+n//sj, 1), (start[j]+n % wj, 1),
                         (start[j]+n//si, -1), (start[i]+n % wi, -1)]
                if augment:
                    terms.append((table[i, j]+n % (si*sj), 1))
                yield terms

    def triples():
        for S in combinations(range(r), 3):
            size = b**sum(k[i] for i in S)
            for n in range(size):
                terms = []
                for j, a in enumerate(S):
                    t = b**k[a]
                    pos = table[S[:j]+S[j+1:]]
                    terms += [(pos+n//t, (-1)**j),
                              (pos+n % (size//t), -(-1)**j)]
                yield terms

    n = rank(rows(True), p)-rank(rows(False), p)-rank(triples(), p)
    expected = comb(r-1, 2)+sum(heights(b, k))
    assert n == expected, (b, k, p, n, expected)
    return n


def check_range(h, m):
    """All subgroups produced by the allowed columns, then all c.

    The vectors of (Z/m)^l are indexed by integers. Subgroups are bitsets.
    Restrict H to the radical by dividing by its intersection with im c.
    """
    l = len(h)
    vectors = list(product(range(m), repeat=l))
    number = {v: j for j, v in enumerate(vectors)}
    sums = [[number[tuple((a+b) % m for a, b in zip(u, v))]
             for u in vectors] for v in vectors]

    def add(group, x):
        answer, y = group, x
        while not (1 << y) & group:
            t = group
            while t:
                bit = t & -t
                answer |= 1 << sums[y][bit.bit_length()-1]
                t ^= bit
            y = sums[y][x]
        return answer

    groups = {1}
    for i in range(max(h)):
        allowed = [j for j, v in enumerate(vectors)
                   if all(v[a] == 0 or i < h[a] for a in range(l))]
        groups = {add(g, x) for g in groups for x in allowed}

    matrices = set()
    edges = list(combinations(range(l), 2))
    for tup in product(range(m), repeat=len(edges)):
        c = [[0]*l for _ in range(l)]
        for (i, j), t in zip(edges, tup):
            c[i][j], c[j][i] = t, -t % m
        image = 1
        for row in c:
            image = add(image, number[tuple(row)])
        matrices.add(image)
    exponent = {}
    for group in groups | matrices:
        exponent[group] = m//gcd(m, *(a for i, v in enumerate(vectors)
                                      if group & (1 << i) for a in v))
    seen = {}
    for image in matrices:
        degree = isqrt(image.bit_count())
        assert degree**2 == image.bit_count()
        for group in groups:
            period = lcm(exponent[image], exponent[group])
            order = group.bit_count()//(group & image).bit_count()
            seen.setdefault(period, set()).add(degree*order)
    g = min([l]+[q+l-j for j, q in enumerate(h, 1)])
    for t in range(1, m+1):
        if m % t == 0:
            bound = t**((g+l)//2)
            assert seen[t] == {i for i in range(t, bound+1, t) if bound % i == 0}
    print(h, m, len(groups), len(matrices), sorted(seen[m]))


def main():
    print("base, characteristic, length lists, largest quotient dimension")
    for b, p, cap in [(2, 2, 7), (2, 3, 5), (2, 5, 5), (3, 2, 4), (3, 3, 3)]:
        vals = [check_dimension(b, k, p) for r in range(2, cap+1)
                for k in combinations_with_replacement(range(1, cap+1), r)
                if sum(k) <= cap and gcd(*k) == 1]
        print(b, p, len(vals), max(vals))
    print("allowed columns, denominator, subgroups, images of c, indices at full period")
    for h, m in [([3]*6, 2), ([9]*6, 2), ([2]*6, 2), ([3]*4+[5]*2, 2),
                 ([3]*4, 3), ([3]*4, 4), ([3]*3, 6), ([3, 5], 12)]:
        check_range(h, m)


if __name__ == "__main__":
    main()
