"""Generate and verify the alternating form of the compressed quadratic construction. Python 3.10+, SymPy.

With --emit write the coefficient-independent instance as compact JSON.
With --sample write the special instance at beta = 4096**625.
Rows of the two-column matrix come first, then one coordinate per track.
A quadruple [c,i,j,k] means c times the wedge of dual coordinates i,j,k.
The target is zero except for the four indicated entries. Slots contain pairs
[index, multiplier] applied to the corresponding input. Indices start at 0.
"""

from collections import Counter
import json
from math import comb, prod, lcm
from itertools import product
from fractions import Fraction
import sys

from sympy import symbols, Poly


def system(uniform):
    """All signed quadratic equations. Primed names end in p in the code."""
    rows, names = [], []

    def var(text):
        names.extend(text.split())
        return symbols(text)

    def add(*eq, target=None):
        assert target is None or len(eq) == 1
        rows.extend((a, target) for a in eq)

    a, c, kappa, modulus = 4096, 32768, 262144, 1155
    # A sample specialized beta checks the chart. For a given list
    # of nu witness positions replace 625 by 5**(nu+2).
    beta = a**625
    if uniform:
        beta = var("beta")
        add(beta, target="beta")
    theta, u = var("t u")
    t = theta
    add(t, target="t")
    if uniform:
        d, b, p = var("d b p")
        add(d - 1 - modulus * (4 * theta + 1) * (2 * u + 1), b - beta * d, p - b * b)
    else:
        d, p = var("d p")
        add(d - 1 - modulus * (4 * theta + 1) * (2 * u + 1), p - (beta**2) * d * d)
    r, q, L = var("r q L")
    lam = 2 * r + 1
    add(q - 1 - (p - 1) * lam, L - q * q)
    ec, ee, i, j, k = var("ec ee i j k")
    e = ec + (a // 2) * lam
    x, z, K = var("x z K")
    g = x - 2 * t - p
    add(e - (p - a) * ee, target="e0")
    add(4 * (e * e + z * z) + i * i + j * j + k * (k + 1) - 16 * a * a * lam**2)
    add(z - x * x, c * K - c * z * ec - (4 * a + 1) * (q + 1) * (q - 1 + lam))
    O, R, s, N = var("O R sig N")
    add(p * O - kappa * q * L, R - (kappa // c) * L * L + q * O)
    S = q / 4 + g + q * (a - 1) * lam + L * e + O * K
    T = (
        O * L
        + q / 2
        - 1
        - (d - 1) * (ec - 1)
        + q * (a - 1) * lam
        + O
        - L * (1 + (a - 1) * lam)
        + R * ec
    )
    T = T + a * (O * (L - q) - R * lam) / (c - 1)
    add(4 * (c - 1) * (s - S - T), N - 64 * O * L)
    Z, Y = var("Z Y")
    X = (N - 1) * Z
    add(4 * (c - 1) * (Z - (s + 1) * N - (s - S) - 1), beta * Y - N * N)
    assert len(names) == 21 + 2 * uniform and len(rows) == 15 + 2 * uniform

    l, w, kp, Lp, W, A, Zp, cc, J = var("l w kp Lp W A Zp cc J")
    Up = 52 * Lp + 2
    C, B = 2 * cc + 1, 2 * X + 1
    add(
        Lp - (2 * l + 1) * Y,
        W - (7 * w + 2) * Y,
        A - Up * (52 * W + 1),
        Zp - Up * (A - Up),
        J - X - 1 - (Zp - 2) * kp,
    )
    PJ, PE, PH, rJ, rE, rH = var("PJ PE PH rJ rE rH")
    F = 13 * rE + 1
    xp, yp, Tp, E, G, Rp, H = var("xp yp Tp E G Rp H")
    add(PE - A * E, PE * PE - 4 * E * E + 4 - 4 * F * F)
    add(PJ + rJ - Zp * J, PJ * rJ - J * J + 1, PH + rH - G * H, PH * rH - H * H + 1)
    add(
        Tp - C * (2 * xp + 1),
        E - 2 * C * Tp,
        G - A - (2 - A) * F,
        Rp - B + C - C * yp,
        H - C - Rp * F,
    )
    eta, D, s1, s2, s3 = var("eta D s1 s2 s3")
    add(
        3 * W * C - 2 * (W * W - 1) - (2 * A - 5) * eta,
        D - Lp * J,
        J * J - 4 * (C - D) ** 2 - 1 - s1 * s1 - s2 * s2 - s3 * (s3 + 1),
    )
    n = len(names)
    assert n == 48 + 2 * uniform and len(set(names)) == n
    assert len(rows) == 34 + 2 * uniform
    out = []
    syms = symbols(" ".join(names))
    for f, target in rows:
        terms = {}
        for indices, coeff in Poly(f, *syms).terms():
            assert sum(indices) <= 2
            key = tuple(sorted(a for a, d in zip(names, indices) for _ in range(d)))
            terms[key] = int(coeff)
        out.append((terms, target))
    return names, out


# Partner at infinity is cc. Use beta at 0 and Y at 1 in the uniform list.
PAIRS = [
    ("xp", "sig", None, 9),
    ("yp", "Z", None, 9),
    ("Tp", "kp", None, 2),
    ("Rp", "u", 3, 4),
    ("ee", "K", 5, 6),
    ("rJ", "eta", 7, 8),
]


def plus(*parts):
    out = Counter()
    for coeff, block in parts:
        for j, a in block.items():
            out[j] += coeff * a
    return {j: a for j, a in out.items() if a}


def slope(i, x, y):
    return y if i is None else plus((i, y), (-1, x))


def multiply(P, Q):
    out = Counter()
    for a, u in P.items():
        for b, v in Q.items():
            out[tuple(sorted(a + b))] += u * v
    return {j: a for j, a in out.items() if a}


def check_expansion(block, coords, terms):
    out = Counter()
    for (i, j), c in block.items():
        assert i < j and c
        for u, v, sign in [(i, j, c), (j, i, -c)]:
            for mon, coeff in multiply(coords[u][0], coords[v][1]).items():
                out[mon] += sign * coeff
    assert {j: a for j, a in out.items() if a} == terms


def construct(uniform, *, two_digits=None):
    """Use the original two lists or the shortened specialized list in Two-Digits."""
    cut = int(two_digits is not None)
    assert not (uniform and cut)
    names, equations = system(uniform) if not cut else two_digits
    PARTNER = "b Y Zp rE t p O PJ A N G".split()
    if uniform:
        PARTNER[0] = "beta"
    else:
        PARTNER[0] = "L"
    ROOTS = range(len(PARTNER))
    slope_y = PARTNER.index("Y")

    def denominator(i):
        return prod(i - j for j in ROOTS if i != j)

    loose = {x for a, b, _, _ in PAIRS for x in (a, b)} | {"PH", "H", "rH", "l", "w"}
    if uniform:
        loose |= {"d", "R"}
    anchored = [a for a in names if a not in loose]
    d = len(anchored)
    assert len(loose) == 17 + 2 * uniform and d == 31 - cut
    assert set(PARTNER) | {"cc"} <= set(anchored)
    extra = [a for a in anchored if a not in PARTNER + ["cc", "ec", "r"]]
    # Anchored coordinates, with (0,a0), ...,(a_(d-1),0).
    one = {(): 1}
    coords = [(one, {}), ({}, one)]
    coeffs = [{(f"c[{j}]",): 1} for j in range(d)]
    coords += list(zip([{}] + coeffs, coeffs + [{}]))
    start = 2
    tracks = [({(0, 1): 1}, "1", 1)]

    def x(row):
        return {(1, row): -1}

    def y(row):
        return {(0, row): 1}

    def zero(block):
        check_expansion(block, coords, {})
        tracks.append((block, None, 1))

    zero(x(start))
    for j in range(d):
        zero(plus((1, y(start + j)), (-1, x(start + j + 1))))
    zero(y(start + d))
    # Linear forms on a_0,...,a_(d-1).
    z0 = len(ROOTS)
    forms = {"cc": {d - 1: 1}, "ec": {z0: 1}, "r": {z0 + 1: 1}}
    if uniform:
        forms["ec"] = {z0 + 1: Fraction(1, 32767)}
        forms["r"] = {z0: Fraction(-1, 8192), z0 + 1: Fraction(1, 8192)}
    for k, i in enumerate(PARTNER):
        forms[i] = {j: Fraction(k**j, denominator(k)) for j in range(d) if k**j}
    for j, i in enumerate(extra, len(ROOTS) + 2):
        forms[i] = {j: 1}
    assert set(forms) == set(anchored)
    # D_i allows integral lifts. Check the Lagrange polynomials explicitly.
    for i in ROOTS:
        lagrange = one
        for j in ROOTS:
            if i != j:
                lagrange = multiply(lagrange, {("v",): 1, (): -j})
        for k in ROOTS:
            assert sum(c * k ** len(a) for a, c in lagrange.items()) == (
                i == k
            ) * denominator(i)
    assert denominator(PARTNER.index("rE")) % 13
    linear = {
        (a,): plus(*[(c, y(start + j)) for j, c in f.items()]) for a, f in forms.items()
    }
    expressions = {(): {(0, 1): 1}, **linear}
    actual = {a: plus(*[(c, coeffs[j]) for j, c in f.items()]) for a, f in forms.items()}

    def mono(a, b):
        return tuple(sorted((a, b)))

    def quad(i, j):
        if i > j:
            i, j = j, i
        return {
            (start + i - t, start + j + 1 + t): -1 for t in range(1 + min(i, d - 1 - j))
        }

    needed = set().union(*(set(row) for row, _ in equations))
    for u, a in enumerate(anchored):
        for b in anchored[u:]:
            if mono(a, b) not in needed:
                continue
            expressions[mono(a, b)] = plus(
                *[
                    (c * v, quad(i, j))
                    for i, c in forms[a].items()
                    for j, v in forms[b].items()
                ]
            )

    def product_row(k, var, row):
        if k is None:
            partner = "cc"
            edges = {(start + d, row): 1}
        else:
            partner = PARTNER[k]
            edges = {
                (start + j, row): Fraction(k**j, denominator(k))
                for j in range(d + 1)
                if k**j
            }
        expressions[mono(var, partner)] = edges

    for a, b, i, j in PAIRS:
        row = len(coords)
        av, bv = {(a,): 1}, {(b,): 1}
        # Solve i*y-x=a, j*y-x=b, with y=a at infinite slope.
        assert i is None or j == i + 1
        v = av if i is None else plus((1, bv), (-1, av))
        u = plus((j, v), (-1, bv))
        assert slope(i, u, v) == av and slope(j, u, v) == bv
        coords.append((u, v))
        for name, k, val in [(a, i, av), (b, j, bv)]:
            actual[name] = val
            expressions[(name,)] = slope(k, x(row), y(row))
            product_row(k, name, row)

    skip = set()
    if uniform:
        row = len(coords)
        actual["d"], actual["R"] = {("d",): 1}, {("R",): 1}
        coords.append((actual["d"], actual["R"]))
        expressions[("d",)], expressions[("R",)] = x(row), y(row)
        expressions[mono("d", "beta")] = {(start, row): Fraction(-1, denominator(0))}
        # det = 32767*(ec*R-ec*d) - 8192*r*R
        expressions[mono("ec", "R")] = {(start + z0 + 1, row): Fraction(1, 32767)}
        skip.update([mono("d", "ec"), mono("r", "R")])
    row, k = len(coords), PARTNER.index("G")
    p, h, r = [{(s,): 1} for s in ("PH", "H", "rH")]
    coords += [(plus((k, p), (-1, h)), p), (plus((k, h), (-1, r)), h)]
    zero(plus((1, slope(k, x(row), y(row))), (-1, y(row + 1))))
    for a, f, val in [
        ("PH", y(row), p),
        ("H", y(row + 1), h),
        ("rH", slope(k, x(row + 1), y(row + 1)), r),
    ]:
        actual[a] = val
        expressions[(a,)] = f
    product_row(k, "H", row)
    joint = mono("PH", "rH")
    square = mono("H", "H")
    expressions[joint] = {(row, row + 1): 1}
    m = len(coords)
    assert len(tracks) == 1 + 2 * (m - 2) - (len(names) - 2)
    assert set(actual) == set(names) - {"l", "w"}
    # The two divisibility equations are coupled by one alternating term.
    label_l = m + len(tracks) + 15 + 2 * uniform - cut
    label_w = label_l + 1
    ll, ww = {("l",): 1}, {("w",): 1}
    actual["l"], actual["w"] = ll, ww
    # Auxiliary independent first and second coordinates before choosing lifts.
    ctx = coords + [({}, {}) for _ in range(label_w + 1 - m)]
    ctx[label_l] = (plus((1, ww), (slope_y, {("iota",): 1})), {("iota",): 1})
    ctx[label_w] = (plus((-1, ll), (slope_y, {("theta",): 1})), {("theta",): 1})
    assert slope(slope_y, *ctx[label_l]) == plus((-1, ww))
    assert slope(slope_y, *ctx[label_w]) == ll
    expressions[mono("l", "Y")] = {
        (start + j, label_w): Fraction(slope_y**j, denominator(slope_y))
        for j in range(d + 1)
    }
    expressions[mono("w", "Y")] = {
        (start + j, label_l): Fraction(-(slope_y**j), denominator(slope_y))
        for j in range(d + 1)
    }

    for terms, rhs in equations:
        assert terms.get(joint, 0) == -terms.get(square, 0)
        if uniform:
            assert terms.get(mono("d", "ec"), 0) == -terms.get(mono("ec", "R"), 0)
            assert 32767 * terms.get(mono("r", "R"), 0) == -8192 * terms.get(
                mono("ec", "R"), 0
            )
        block = plus(
            *[
                (c, expressions[key])
                for key, c in terms.items()
                if key != square and key not in skip
            ]
        )
        scale = lcm(*(q.denominator for q in block.values()))
        if m + len(tracks) in (label_l, label_w):
            scale = (7 if m + len(tracks) == label_l else 2) * abs(denominator(slope_y))
        assert all((scale * q).denominator == 1 for q in block.values())
        integral = {edge: int(scale * q) for edge, q in block.items()}

        def value(key):
            val = one
            for a in key:
                val = multiply(val, actual[a])
            return val

        target = plus(*[(scale * c, value(key)) for key, c in terms.items()])
        check_expansion(integral, ctx, target)
        tracks.append((integral, rhs, scale))

    rank = m + len(tracks)
    assert rank == 111 + 3 * uniform - 3 * cut
    triples, slots = [], {}
    for k, (block, rhs, scale) in enumerate(tracks, m):
        if rhs:
            assert rhs not in slots
            slots[rhs] = [k, scale]
        for (i, j), c in sorted(block.items()):
            assert 0 <= i < j and m <= k < rank and c
            if j < m:
                triples.append([c, i, j, k])
            elif k == label_l:
                assert i < m and j == label_w
                triples.append([-c, i, k, j])
            else:
                assert k == label_w and j == label_l and i < m
    assert set(slots) == ({"1", "t", "beta", "e0"} if uniform else {"1", "t", "e0"})
    assert len(set(tuple(t[1:]) for t in triples)) == len(triples)
    tensor = {"rank": rank, "rows": m, "slots": slots, "triples": triples}
    rebuilt = [dict() for _ in tracks]
    for c, i, j, k in json.loads(json.dumps(tensor))["triples"] if uniform else triples:
        rebuilt[k - m][i, j] = c
        if j >= m:
            rebuilt[j - m][i, k] = -c
    assert rebuilt == [b for b, _, _ in tracks]
    # For the reverse direction, all ordinary track rows vanish and
    # the two exceptional rows are horizontal. Every primal contraction
    # except possibly the first vanishes termwise.
    reverse = coords + [({}, {}) for _ in tracks]
    reverse[label_l] = (ww, {})
    reverse[label_w] = (plus((-1, ll)), {})
    primal = [Counter() for _ in range(m)]
    for c, i, j, k in triples:
        primal[i][j, k] += c
        if j < m:
            primal[j][i, k] -= c
    for block in primal[1:]:
        check_expansion(block, reverse, {})
    # Coordinate zero is forced by alternating contraction and the
    # already checked equations at all other coordinates, since x0=1
    # and every nonzero target is on a row with zero lifted entries.
    assert all(reverse[j] == ({}, {}) for j, _ in slots.values())
    return tensor


def carries():
    a, c, kappa, modulus = 4096, 32768, 262144, 1155
    # A homogeneous system A*1 - 1^2 = 0 and (2t)*A - 2A*1 = 0.
    # 0,1,4,16 have distinct unordered sums of three, just as in the proof.
    M, d = 81, 2**60
    beta = a**M
    p = (beta * d) ** 2
    q = p**M
    L, lam = q**2, (q - 1) // (p - 1)
    O = kappa * q**3 // p
    R, N = q * O * (p // c - 1), 64 * O * L
    assert p * O == kappa * q * L and R == (kappa // c) * L * L - q * O
    assert N % 3 == 1 and N % beta == 0

    def coeff(v):
        return (
            1
            + v**4
            + v**16
            - 2 * v ** (M - 2)
            + v ** (M - 17)
            + v ** (M - 12)
            - 2 * v ** (M - 13)
        )

    def prog(v):
        return coeff(v) + a // 2 * ((v**M - 1) // (v - 1))

    ec, e, e0 = coeff(p), prog(p), prog(a)
    assert (e - e0) % (p - a) == 0 and e0 >= beta // 4
    W = (a - 1) * lam
    low = q // 2 - 1 - (d - 1) * (ec - 1)
    high = q * ((p // c - 1) * ec + a * (p // c) * lam)
    T = O * L + low + q * W + O - L * (1 + W) + O * high
    assert T == O * L + low + q * W + O - L * (1 + W) + R * ec + a * (
        O * (L - q) - R * lam
    ) // (c - 1)
    assert all(0 <= h < q for h in (low, W))
    Y = N * N // beta
    checks = 0
    for t, A, U in product([0, 1], [0, 1, d - 1], [0, 7]):
        assert (d - 1) % (modulus * (4 * t + 1)) == 0
        g = U * p**4 + A * p**16
        x = 2 * t + p + g
        z = x * x
        assert 4 * (e * e + z * z) < 16 * a * a * lam * lam
        K = z * ec + (4 * a + 1) * (q + 1) * (q - 1 + lam) // c
        S = q // 4 + g + q * W + L * e + O * K
        assert 0 < S < N and 0 < T < N
        assert K // q % p == (4 * a + 1) * (p // c) + 2 * (A - 1)
        assert K // (q * p**4) % p == (4 * a + 1) * (p // c) + 2 * ((2 * t) * A - 2 * A)
        valid = A == 1 and t == 1
        assert ((K & high) == 0) == valid
        tau = S.bit_count() + T.bit_count() - (S + T).bit_count()
        assert (tau == 12 * M) == valid
        assert tau >= 12 * M
        if not U and A:
            Z = (S + T + 1) * N + T + 1
            X = (N - 1) * Z
            assert (
                X % 3 == 0
                and 3 * Y <= X <= Y * Y
                and Y.bit_count() == 1
                and (Y.bit_length() - 1) % 3 == 0
            )
            assert X.bit_count() == 2 * (N.bit_length() - 1) - tau
            assert (X.bit_count() == Y.bit_length() - 1) == valid
        checks += 1
    print(checks, "quadratic carry evaluations, including four full X tests")


def diagonal():
    from random import Random

    rng = Random(417)
    # Four labels, three active positions, two additional inactive
    # positions. Include a product, a doubling, a square and a sum.
    n = [5 ** (i + 1) for i in range(8)]
    a, b, c = n[3:6]
    rules = {
        0: [(1, 1, a), (-1, 1, 1)],
        n[0]: [(1, 0, a), (-2, b, 1)],
        n[1]: [(1, a, 1), (1, b, 1), (-2, c, 1)],
        n[2]: [(1, a, b), (-2, c, 1)],
    }
    M = 5**10
    coeff = Counter({w: 1 for w in [0, *n]})
    for label, terms in rules.items():
        for scalar, x, y in terms:
            r = M + label - x - y
            assert M // 2 < r < M and r not in coeff and label not in (x, y)
            coeff[r] = scalar * (1 + int(x == y))
            assert coeff[r] in (-2, 1)
    assert coeff[M - 2] == -2
    for _ in range(100):
        values = {0: 2 * rng.randrange(10**6), 1: 1}
        values.update({w: rng.randrange(10**6) for w in n})
        out = Counter()
        for l, u in values.items():
            for j, v in values.items():
                for k, y in coeff.items():
                    out[l + j + k] += u * v * y
        for label in [0, *n]:
            residual = sum(s * values[i] * values[j] for s, i, j in rules.get(label, []))
            assert out[M + label] == 2 * residual
        assert max(out) < M + 3 * max(n)
        for k in coeff:
            if k > M // 2:
                assert out[M + k] == 0
    a, delta = 4096, 4096
    base = (4 * a + 1) * delta
    for t in range(-delta // 2 + 1, delta // 2):
        assert ((base + t) & (a * delta)) == 0
        assert (((base + t) & (a * delta + delta - 1)) == 0) == (t == 0)
    for e in [-2, 1]:
        assert base & (a * delta + (delta - 1) * e) == 0
    print("900 diagonal evaluations and 4095 signed mask perturbations checked")


def lucas(A, n):
    u, v = 0, 1
    for _ in range(n):
        u, v = v, A * v - u
    return u, 2 * v - A * u


def pell():
    for A in [-102, -50, 54, 106]:
        B = 3
        C, _ = lucas(A, B)
        m = 2 * B * C
        E, double = lucas(A, m)
        F = double // 2
        assert F % 13 == 1 and F % C == 1
        assert E % (4 * C * C) == 2 * C * C
        assert (A * E) ** 2 - 4 * E**2 + 4 == 4 * F**2
        G = A + (2 - A) * F
        H, root = lucas(G, B)
        assert (H - C - (B - C) * F) % (C * F) == 0
        assert (G * H) ** 2 - 4 * H**2 + 4 == root**2
        assert (3 * (2**B) * C - 2 * (2 ** (2 * B) - 1)) % (2 * A - 5) == 0

    # Quotient calculation with smaller parameters than the main theorem.
    for X in [21, 42]:
        B, Y = 2 * X + 1, 2 ** X.bit_count()
        W = 2**B
        V = 52 * W
        L = (V + 1) ** (2 * X) // (V**X)
        assert (W // Y) % 7 == 2 and L % (2 * Y) == Y and L % V == comb(2 * X, X)
        U = 52 * L + 2
        A, Z = U * (V + 1), U * U * V
        C, _ = lucas(A, B)
        J, _ = lucas(Z, X + 1)
        assert 2 * abs(C - L * J) < J and (J - X - 1) % (Z - 2) == 0
        assert (3 * W * C - 2 * (W * W - 1)) % (2 * A - 5) == 0


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    if sys.argv[1:] == ["--sample"]:
        if hasattr(sys, "set_int_max_str_digits"):
            sys.set_int_max_str_digits(50000)
        print(json.dumps(construct(False), separators=(",", ":")))
        return
    if sys.argv[1:] == ["--emit"]:
        print(json.dumps(construct(True), separators=(",", ":")))
        return
    assert len(sys.argv) == 1
    for uniform in [False, True]:
        data = construct(uniform)
        print(
            "variables",
            48 + 2 * uniform,
            "equations",
            34 + 2 * uniform,
            "rows",
            data["rows"],
            "tracks",
            data["rank"] - data["rows"],
            "rank",
            data["rank"],
            "triples",
            len(data["triples"]),
        )
        if uniform:
            print("uniform target", data["slots"])
    print("all setup pivots and normalized coefficients checked")
    diagonal()
    carries()
    pell()
    print("four signed Pell tests and two quotients checked")


if __name__ == "__main__":
    main()
