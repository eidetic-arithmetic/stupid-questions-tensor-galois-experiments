"""Exact finite checks for The Fixed Letters of an Unknown Alphabet.

Only the final S3 calculation uses Decimal, to illustrate convergence
of the filtered entropy. The proof of the limit is analytic.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd


def compose(x, y):
    return tuple(x[j] for j in y)


def generated(n, gens):
    todo = [tuple(range(n))]
    seen = set(todo)
    for x in todo:
        for y in gens:
            z = compose(x, y)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    return sorted(seen)


def powerset(x):
    return (s for n in range(len(x) + 1) for s in combinations(x, n))


def group_data(group):
    size = len(group)
    index = {x: i for i, x in enumerate(group)}
    mul = [[index[compose(a, b)] for b in group] for a in group]
    inv = [a.index(0) for a in mul]
    conj = [[mul[v][inv[g]] for v in row] for g, row in enumerate(mul)]

    def closure(gens):
        todo = [0]
        seen = set(todo)
        for v in todo:
            for g in gens:
                x = mul[v][g]
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
        return frozenset(seen)

    # Adjoin one generator to a representative of each subgroup class.
    todo = [()]
    seen = {}
    reps = []
    orbit = {}
    for gens in todo:
        a = closure(gens)
        if a in seen:
            continue
        reps.append(a)
        orbit[a] = {frozenset(c[i] for i in a) for c in conj}
        for u in orbit[a]:
            seen[u] = a
        for x in range(size):
            if x not in a:
                todo.append(gens + (x,))
    reps.sort(key=lambda x: (len(x), sorted(x)))
    cyc = {seen[closure((x,))] for x in range(size)}
    marks = [[size * sum(c <= j for c in orbit[i]) // (len(orbit[i]) * len(j))
              for j in reps] for i in reps]
    assert all(marks[i][i] and not any(marks[i][:i]) for i in range(len(reps)))
    mu = {}
    for j in sorted(seen, key=len, reverse=True):
        mu[j] = 1 if len(j) == size else -sum(mu[k] for k in mu if j < k)
    normal = [j for j in reps[:-1] if len(orbit[j]) == 1]
    old = any(sum(len(j) * v for j, v in mu.items() if j <= n) for n in normal)
    return (marks, [len(x) for x in reps],
            [i for i, a in enumerate(reps) if a in cyc], mu[reps[0]], old)


def mark(M, v):
    return [sum(a*b for a, b in zip(row, v)) for row in M]


def triangular(M, target):
    out = [F(0)] * len(M)
    for j in reversed(range(len(M))):
        out[j] = F(target[j] - sum(a*b for a, b in zip(M[j], out)), M[j][j])
    assert mark(M, out) == target
    return out


def verify(name, group):
    M, orders, cyclic, mu, old = group_data(group)
    n = len(M)
    cones = [{c for c in cyclic if M[c][j]} for j in range(n)]
    maximal = [c for c in cyclic if all(c == d or not M[c][d] for d in cyclic)]
    family = next(s for s in powerset(maximal)
                  if all(not set(s) <= t for t in cones[:-1]) and s)
    height = {}
    for c in reversed(cyclic):
        height[c] = 1 + max((height[d] for d in height if M[c][d]), default=-1)
    exponents = [0] * n
    x = [1 + j % 3 for j in range(n)]
    top = mark(M, x)[-1]
    b0 = triangular(M, [a*a for a in mark(M, x)])
    for s in powerset(family):
        weights = {c: 2 + height[c] - (c in s) for c in cyclic}
        w = [min(weights[c] for c in t) for t in cones]
        for j in range(n):
            exponents[j] += (-1)**len(s) * w[j]
        # Verify the feasible comparison in the proof with exact rationals.
        t = 10**6
        y = mark(M, [x[j] + (t**w[j] if j in cyclic else 0) for j in range(n)])
        b = triangular(M, [a*a for a in y])
        assert all(a > 0 and a.denominator == 1 for a in b)
        d = [F(0) if j in cyclic else F(t**w[j], 10**9) for j in range(n)]
        optimum = {}
        for c in reversed(cyclic):
            phi = sum(gcd(i, orders[c]) == 1 for i in range(1, orders[c] + 1))
            gamma = F(phi, orders[c] * M[c][c])
            optimum[c] = b[c] / (2 * gamma * y[c])
            d[c] = (optimum[c] - sum(a*z for a, z in zip(M[c], d))) / M[c][c]
        assert all(a > 0 for a in d)
        z = mark(M, d)
        assert all(z[c] == optimum[c] for c in cyclic)
        assert all(b[j] == b0[j] for j in range(n) if j not in cyclic)
    assert exponents == [0] * (n - 1) + [1]
    assert sum(a*b for a, b in zip(exponents, b0)) == top*top
    print(f'{name:9s} order {len(group):3d}, {n:2d} classes, mu {mu:4d}, '
          f'normal test {int(old)}, selected orders {[orders[c] for c in family]}')


def s3_pressure(t, s, x):
    # Orbit multiplicities in the order regular, H/C2, H/C3, fixed.
    r, a, b, f = [D(k + 1) for k in x]
    r += t**3
    a += t**(2 - (0 in s))
    b += t**(2 - (1 in s))
    n, m, l = 6*r + 3*a + 2*b + f, a + f, 2*b + f
    bH = f*f
    b2 = m*m - bH
    b3 = (l*l - bH)/2
    b1 = (n*n - 3*b2 - 2*b3 - bH)/6
    # Assign all log weight of the fixed mark to a smaller cyclic
    # mark. The independent optima are feasible in one branch.
    for k in (2, 3):
        z = 3*b1/n
        y2 = (b2 + bH*(k == 2))/m
        y3 = 3*(b3 + bH*(k == 3))/(2*l)
        q = min(y2, y3)
        if q == (y2 if k == 2 else y3) and z >= 3*y2 + y3 - 3*q:
            return (b1*z.ln() + b2*y2.ln() + b3*y3.ln() + bH*q.ln()
                    - (n*z + 3*m*y2 + 2*l*y3)/3)
    raise ArithmeticError('sample lies outside the two analytic branches')


def double_filter(start, x):
    values = []
    for i in range(13):
        t = start * (2**i)
        values.append(sum((-1)**len(s)*s3_pressure(t, s, x)
                          for s in powerset([0, 1])))
    for power in range(1, 7):
        for _ in range(2):
            a = 2**power
            values = [(v - a*u)/(1-a) for u, v in zip(values, values[1:])]
    return values[0] / start.ln()


def main():
    verify('1', [(0,)])
    verify('C4', generated(4, [(1, 2, 3, 0)]))
    for n in (2, 3):
        verify('C2^'+str(n), [tuple(k ^ i for i in range(2**n)) for k in range(2**n)])
    verify('D8', generated(4, [(1, 2, 3, 0), (0, 3, 2, 1)]))
    verify('S3', list(permutations(range(3))))
    verify('S4', list(permutations(range(4))))
    for n in [4, 5]:
        verify('A'+str(n), [p for p in permutations(range(n))
               if sum(p[i] > p[j] for i, j in combinations(range(n), 2)) % 2 == 0])
    gl = generated(8, [tuple(((i << 1) & 7) + (i >> 2) for i in range(8)),
                       tuple(i ^ ((i & 1) << 1) for i in range(8))])
    assert len(gl) == 168
    verify('GL(3,2)', gl)
    M, sizes, cyc, mu, old = group_data(gl)
    diff = triangular(M, [0] * (len(M)-1) + [1])
    assert mu == 0 and not old and all(a.denominator == 1 for a in diff)
    pos = [max(0, int(a)) for a in diff]
    neg = [max(0, int(-a)) for a in diff]
    xp, yp = mark(M, pos), mark(M, neg)
    assert xp[:-1] == yp[:-1] and xp[0] == 106 and xp[-1] == 1 and yp[-1] == 0
    assert all(not ({4, 7} <= {sizes[c] for c in cyc if M[c][j]})
               for j in range(len(M)-1))
    print('GL(3,2) signed orbits by stabilizer order',
          [(u, int(b)) for u, b in zip(sizes, diff) if b])
    print('Both sides have 106 letters. Common proper marks:', *xp[:-1])
    with localcontext() as ctx:
        ctx.prec = 320
        for x in [(1, 0, 0, 2), (0, 2, 1, 0)]:
            seq = [double_filter(D(10)**k, x) for k in (4, 12, 36)]
            goal = (x[-1]+1)**2
            print('S3', x, 'filtered values', *(f'{a:.6f}' for a in seq), 'limit', goal)
            assert abs(seq[-1]-goal) < abs(seq[0]-goal) and abs(seq[-1]-goal) < D('0.5')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    main()
