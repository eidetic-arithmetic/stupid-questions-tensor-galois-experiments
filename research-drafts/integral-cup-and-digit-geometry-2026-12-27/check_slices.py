"""Rational certificates for the ternary laws in Slices. Standard library only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import factorial, prod
from functools import cache

# Three rows, three columns. Entries count coordinates. The two integer
# weights are normalized by 10^4 and 10^6, respectively.
DATA = """
010010400 6559 655755
002002002 2330 232958
000021300  983 98287
000000510   56 5587
011011200   54 5436
001001013   11 1107
020110200    4 423
110110110    2 160
001022100    1 146
000003102    0 49
001001310    0 33
000000024    0 23
010100121    0 13
010010211    0 6
000012012    0 5
031100100    0 4
000012201    0 2
010100310    0 2
000120120    0 1
000030210    0 1
001010301    0 1
000021111    0 1
"""


def counts(which):
    """Joint, slope and layer histograms, with mass per histogram."""
    joint = defaultdict(Q)
    slope = defaultdict(Q)
    layers = [defaultdict(Q) for _ in range(3)]
    for row in DATA.strip().splitlines():
        s, *w = row.split()
        digits = tuple(map(int, s))
        assert len(digits) == 9 and sum(digits) == 6
        if w[which] == '0':
            continue
        mats = set(permutations((digits[:3], digits[3:6], digits[6:])))
        weight = Q(int(w[which]), len(mats)*[10_000, 1_000_000][which])
        for m in mats:
            joint[sum(m, ())] += weight
            slope[tuple(map(sum, m))] += weight
            total = tuple(map(sum, zip(*m)))
            for a in range(3):
                u = tuple(total[i]-m[a][i]+m[a][(i+1) % 3] for i in range(3))
                assert sum(u) == 6 and (u[1]+2*u[2]) % 3 == 1
                layers[a][u] += weight
    assert layers[0] == layers[1] == layers[2]
    assert sum(joint.values()) == sum(slope.values()) == sum(layers[0].values()) == 1
    return joint, slope, layers[0]


def atanhlog(x, terms=20):
    assert 1 <= x <= 2
    u = (x-1)/(x+1)
    low = 2*sum(u**j/j for j in range(1, 2*terms, 2))
    err = 2*u**(2*terms+1)/((2*terms+1)*(1-u*u))
    return low, low+err


@cache
def logbounds(x):
    x = Q(x)
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    return tuple(a+k*b for a, b in zip(atanhlog(x), atanhlog(Q(2))))


def entropy(dist):
    out = [Q(0), Q(0)]
    for shape, weight in sorted(dist.items()):
        orbit = factorial(sum(shape))//prod(factorial(x) for x in shape)
        for j, v in enumerate(logbounds(orbit/weight)):
            out[j] += weight*v
    return out


def fmt(pair):
    scale = 10**10
    a = pair[0]*scale
    b = pair[1]*scale
    return '[{}.{:010}, {}.{:010}]'.format(a//scale, (a//1) % scale,
                                             (-(-b//1))//scale, (-(-b//1)) % scale)


def certify(k, lo, hi):
    j, s, u = (entropy(p) for p in counts(k))
    R = j[0]-s[1], j[1]-s[0]
    assert s[0] > R[1] > 0
    low = (u[0]-R[1])/(s[1]-R[0])
    high = (u[1]-R[0])/(s[0]-R[1])
    assert logbounds(Q(lo))[1] < low*logbounds(3)[0]
    assert high*logbounds(3)[1] < logbounds(Q(hi))[0]
    print([9, 22][k], "classes")
    for label, pair in zip(("joint", "slope", "layer", "conditional", "ratio"),
                           (j, s, u, R, (low, high))):
        print(label, fmt(pair))
    print("base strictly between", lo, "and", hi)
    if k:
        assert Q('1.73586')*high < 1
        print("reciprocal ratio above 1.73586")


def partial_binomial(m, b, l):
    # b^m times the lower tail at success probability 1/b.
    term = (b-1)**m
    value = term
    for j in range(1, l+1):
        term, rem = divmod(term*(m-j+1), j*(b-1))
        assert rem == 0
        value += term
    return value


def flat(q, r, m, ell, saving):
    d = m*q**(r-2)
    den = (q*q)**m
    assert 2*q**r*(den-partial_binomial(m, q*q, ell)) <= den
    h = 8*(r*d*logbounds(q)[1]+2)
    copies = -(-h//1)
    assert copies*partial_binomial(m, q, ell)*10**saving < q**m
    print(q, r, r+d, ell, copies, 'density < 10^(-%d)' % saving)


def norm_test(q):
    # Prime fields. Test every linear perturbation of one anisotropic norm.
    if q == 2:
        def norm(x, y):
            return x*x+x*y+y*y
    else:
        squares = {x*x % q for x in range(q)}
        delta = next(x for x in range(q) if x not in squares)

        def norm(x, y):
            return x*x-delta*y*y
    centers = set()
    for i in range(q):
        for j in range(q):
            fibers = [[] for _ in range(q)]
            for x in range(q):
                for y in range(q):
                    fibers[(norm(x,y)+i*x+j*y) % q].append((x,y))
            assert sorted(map(len, fibers)) == [1]+[q+1]*(q-1)
            centers.add(next(a[0] for a in fibers if len(a) == 1))
    assert len(centers) == q*q

if __name__ == "__main__":
    assert __debug__
    certify(0, '1.8830671', '1.8830672')
    certify(1, '1.8830457', '1.8830458')

    # The logarithmic comparison in Proposition 5.1.
    assert logbounds(Q("1.82491"))[1]*209357544569848128 < (
        logbounds(3)[0]*114631769327023765)
    print("ternary lower base > 1.82491")
    primes = [2, 3, 5, 7, 11, 31]
    for prime in primes:
        norm_test(prime)
    print("all linear perturbations of the plane norm verified for", primes)
    print("q r n threshold copies upper_bound")
    for case in [(2, 2, 2000, 522, 100), (3, 2, 1000, 127, 46),
                 (3, 3, 1200, 156, 53), (5, 2, 5000, 229, 214),
                 (7, 2, 7000, 171, 248), (11, 2, 11000, 117, 286),
                 (31, 2, 31000, 52, 346), (31, 3, 31000, 58, 337)]:
        flat(*case)
