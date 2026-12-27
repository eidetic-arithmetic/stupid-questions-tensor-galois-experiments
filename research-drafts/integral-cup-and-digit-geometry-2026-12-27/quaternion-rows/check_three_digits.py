"""One Mask for Two Tests. Run with leancap-run python3 -B check_three_digits.py.

--emit gives a 104-coordinate example, with the toy test w=1, Tw=2w^2.
Only this toy instance uses the combined square -2w^2 (mask 4*delta+4).
"""

from collections import Counter
from fractions import Fraction as Fr
from itertools import product
import json
from math import prod, lcm
from random import Random
import sys

from sympy import Poly, symbols

from check_carry import check_expansion, multiply, plus, slope, system

M, A, C = 451, 2**60, 2**21
BETA, KAPPA, D5 = A**M, A * 64, 120**2
LAM0 = 1 + 2 * D5 * next(i for i in range(7) if (1 + 2 * D5 * i) % 7 == 3)
assert M % 1575 == LAM0 % 1575 and A % 1575 == 1
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def front():
    names = "t u p r q L fp ee i j k x z O R sig N Z Y".split()
    args = symbols(names)
    t, u, p, r, q, L, fp, ee, i, j, k, x, z, O, R, sig, N, Z, Y = args
    T, lam = 2 * t + 2, LAM0 + 14 * D5 * r
    f, e, W = C * fp, C * fp + A // 2 * lam, (A - 1) * lam
    K = (C // 2 + 1) * (q + 1) * (q - 1 + lam) / C + z * f + 2 * q * (p - C)
    S = K + L * (q / 2 + x - T) + O * W + R * e + N / 64
    T1 = (
        q * (8 * (q - 1 + lam) + f) / C
        + L * (q / 2 - 1 + (p / C - 1) - fp)
        + O * W + N / 64 - R * (1 + W)
    )
    rows = [
        (t, "t"),
        (p - BETA**3 * (1 + 1155 * (4 * t + 1) * (2 * u + 1)), None),
        (q - 1 - (p - 1) * lam, None),
        (L - q**2, None),
        (e - (p - A) * ee, "e0"),
        (z - x**2, None),
        (4 * (e**2 + z**2) + i**2 + j**2 + k * (k + 1) - 16 * A**2 * lam**2, None),
        (O - q * L, None),
        (p * R - KAPPA * L**2, None),
        (N - 64 * q * R, None),
        (C * (sig - S - T1), None),
        (C * (Z - (sig + 1) * N - (sig - S) - 1), None),
        (BETA * Y - N**2, None),
    ]
    out = []
    for eq, target in rows:
        values = {}
        for exps, c in Poly(eq, *args).terms():
            assert sum(exps) <= 2 and c == int(c)
            m = tuple(sorted(a for a, d in zip(names, exps) for _ in range(d)))
            values[m] = int(c)
        out.append((values, target))
    old_names, old = system(False)
    names += old_names[21:]
    out += old[15:]
    assert len(names) == len(set(names)) == 46 and len(out) == 32
    return names, out


def tests():
    rng = Random(285)
    delta = 2**62
    p, a0, mask = C * delta, (C // 2 + 1) * delta, 9 * delta - 1
    examples = [0, -delta, delta, -p, p, 7 * p, -delta**2, delta**2]
    for step in (1, delta // C, delta, p):
        limit = 640 * delta**2 // step
        examples += [step * rng.randint(-limit, limit) for _ in range(8000)]
    good = Counter()
    for n in examples:
        assert abs(n) <= 640 * delta**2
        k0, a = divmod(a0 - C * n, p)
        k1, b = divmod(a0 + n + k0, p)
        h = a0 + k1
        assert 0 <= h < p
        assert (not (a | b | h) & mask) == (n == 0)
        if n and not a & mask:
            good[1] += 1
            if not b & mask:
                good[2] += 1
    assert good[1] > good[2] > 0
    print(len(examples), "signed three-digit tests, nonzero passes after one and two:",
          good[1], good[2])
    labels = [16 * 5**i for i in range(1, 9)]
    w, v, h = labels[3:6]
    rules = {
        0: [(-1, w, w)],
        labels[0]: [(1, 0, w), (-2, v, w)],
        labels[1]: [(1, v, h), (-1, w, w), (-1, labels[6], labels[6])],
        labels[2]: [(1, v, w), (-2, h, w)],
    }
    top = 4 * labels[-1] + 101
    shifts = [j + r for j in rules if j for r in (1, 2)]
    coeff = {j: 1 for j in [0, *labels, *shifts]}
    for j, row in rules.items():
        for sign, x, y in row:
            n = top + j - x - y
            assert n not in coeff
            coeff[n] = sign * (1 + (x == y))
    for _ in range(100):
        actual = {i: rng.randrange(delta) for i in [0, *labels, *shifts]}
        out = Counter({top: 2})
        for i, j, k in product(actual, actual, coeff):
            out[i + j + k] += actual[i] * actual[j] * coeff[k]
        for l in [0, *labels]:
            val = 2 * (l == 0) + 2 * sum(
                s * actual[x] * actual[y] for s, x, y in rules.get(l, [])
            )
            assert out[top + l] == val
            assert all(not out[top + l + i] for i in range(-5, 6) if i)
    print("9900 spaced coefficients checked with arbitrary extra digits")

def blocks():
    # Use the sparse shifts directly, to avoid dense products.
    b, c, d = 60 * M, 21, 60
    m, n = 3 * b + d, (3 * b + d) * M
    p, q, delta = 1 << m, 1 << n, 1 << (m - c)
    R, N = 4 * n + 66 - m, 5 * n + 72 - m  # exponents
    lam = sum(1 << (m * i) for i in range(M))
    assert lam % (14 * D5) == LAM0 % (14 * D5)
    code = {0: 1, 16: 1, 17: 1, 18: 1, 64: 1,
            M - 128: -2, M + 16 - 64: 1, M + 16 - 128: -4}
    f = Counter()
    for pos, a in code.items():
        f[pos + 1] += a
        f[pos] -= C * a
    value = lambda v: sum(a << (i * v) for i, a in f.items())
    fp = value(m)
    e0 = value(60) + (A // 2) * ((BETA - 1) // (A - 1))
    e = fp + (lam << 59)
    assert fp % C == 0 and BETA // 2 <= e0 < BETA
    assert all(0 <= a + A // 2 < A for a in f.values())
    W = (lam << 60) - lam
    T1 = (
        ((8 * (q - 1 + lam) + fp) << (n - c))
        + ((q // 2 - 1 + delta - 1 - (fp >> c)) << (2 * n))
        + (W << (3 * n)) + (1 << (N - 6)) - ((W + 1) << R)
    )
    base = (q - 1 + lam) << (n - c)
    base += (q - 1 + lam) >> c
    base += base << (c - 1)
    base += (p - C) << (n + 1)
    assert 0 < T1 < (1 << N)
    for t, w in [(0, 1), (1, 1), (0, 0), (0, 2)]:
        T = 2 * (t + 1)
        assert (2**d - 1) % lcm(1155 * (4 * t + 1), 1575) == 0
        zf = T**2 * fp + ((2 * T * w * fp) << (64 * m)) + ((w**2 * fp) << (128 * m))
        K = base + zf
        S = K + ((q // 2 + (w << (64 * m))) << (2 * n))
        S += (W << (3 * n)) + (e << R) + (1 << (N - 6))
        assert 0 < S < (1 << N)
        carries = S.bit_count() + T1.bit_count() - (S + T1).bit_count()
        assert (carries == b) == (w == 1 and t == 0)
        if carries == b:
            # Read the three successive blocks of X, without constructing a dense square.
            xbits = 2 * N + (S + T1).bit_length()
            wt = (N - T1.bit_count()) + (N - S.bit_count()) + (S + T1).bit_count()
            assert wt == 2 * N - b and wt % 3 == 0 and N % 2 == 0
            assert wt + 3 < xbits < 2 * wt
    print("4 full block tests, accepted X bit length", xbits)


def chart(signs):
    high = "q fp i j k x z R Lp W J PE E D s1 s2 s3 cc".split()
    if signs:
        high = [v for v in high if v not in ("i", "j", "k", "s1", "s2", "s3")]
    return high, 11 + len(high)


def tensor(signs=False):
    """Build the actual form, compare all of its equation contractions symbolically."""
    names, equations = front()
    partners = "L Y Zp t p r PJ A rE N G".split()
    slopes = range(11)
    denom = [prod(k - i for i in slopes if i != k) for k in slopes]
    pairs = [
        ("Tp", "sig", None, 9), ("Rp", "Z", 8, 9), ("kp", "u", 2, 3),
        ("ee", "O", 4, 5), ("rJ", "eta", 6, 7),
    ]
    high, d = chart(signs)
    if signs:
        removed = {"i", "j", "k", "s1", "s2", "s3"}
        names = [a for a in names if a not in removed]
        for i in (6, 31):
            terms, target = equations[i]
            assert not target and any(removed.intersection(key) for key in terms)
            equations[i] = ({m: -a for m, a in terms.items() if not removed.intersection(m)}, None)
    anchor = partners + high
    assert denom[5] == -D5 and denom[8] % 13
    one = {(): 1}
    basis = [{(f"b{j}",): 1} for j in range(d)]
    ctx = [(one, {}), ({}, one)] + list(zip([{}] + basis, basis + [{}]))
    X = lambda i: {(1, i): -1}
    Y = lambda i: {(0, i): 1}
    mono = lambda *a: tuple(sorted(a))
    tracks = [({(0, 1): 1}, "1", 1)]
    expressions = {(): {(0, 1): 1}}
    actual = {}

    def zero(block):
        check_expansion(block, ctx, {})
        tracks.append((block, None, 1))

    zero(X(2))
    for j in range(d):
        zero(plus((1, Y(j + 2)), (-1, X(j + 3))))
    zero(Y(d + 2))
    forms = {a: {11 + i: 1} for i, a in enumerate(high)}
    for i, a in enumerate(partners):
        forms[a] = {j: Fr(i**j, denom[i]) for j in range(d) if i**j}
        lag = one
        for j in slopes:
            if i != j:
                lag = multiply(lag, {("v",): 1, (): -j})
        for k in slopes:
            assert sum(c * k**len(key) for key, c in lag.items()) == (k == i) * denom[i]
    for a, val in forms.items():
        expressions[a,] = plus(*[(c, Y(j + 2)) for j, c in val.items()])
        actual[a] = plus(*[(c, basis[j]) for j, c in val.items()])

    def quad(i, j):
        i, j = sorted((i, j))
        return {(2 + i - k, 3 + j + k): -1 for k in range(min(i, d - 1 - j) + 1)}

    needed = set().union(*(set(row) for row, target in equations))
    for a, b in (key for key in needed if len(key) == 2):
        if a in anchor and b in anchor:
            expressions[a, b] = plus(*[
                (c * e, quad(i, j)) for i, c in forms[a].items() for j, e in forms[b].items()
            ])

    def read(a, i, row, sign=1):
        actual[a] = {(a,): 1}
        expressions[a,] = plus((sign, slope(i, X(row), Y(row))))
        if i is None:
            expressions[mono(a, "cc")] = {(2 + d, row): sign}
        else:
            expressions[mono(a, partners[i])] = {
                (j + 2, row): Fr(sign * i**j, denom[i]) for j in range(d + 1) if i**j
            }

    for a, b, i, j in pairs:
        read(a, i, len(ctx))
        read(b, j, len(ctx))
        v = actual[a] if i is None else plus((1, actual[b]), (-1, actual[a]))
        u = plus((j, v), (-1, actual[b]))
        ctx.append((u, v))
    row = len(ctx)
    read("H", 10, row)
    p, h, t = [{(a,): 1} for a in ("PH", "H", "rH")]
    ctx += [(plus((10, p), (-1, h)), p), (plus((10, h), (-1, t)), h)]
    zero(plus((1, slope(10, X(row), Y(row))), (-1, Y(row + 1))))
    actual["PH"], actual["rH"] = p, t
    expressions["PH",] = Y(row)
    expressions["rH",] = slope(10, X(row + 1), Y(row + 1))
    expressions["PH", "rH"] = {(row, row + 1): 1}

    rows = len(ctx)
    start = rows + len(tracks)
    assert (rows, start) == (d + 10, 2 * d + 14)
    end = start + len(equations)
    loose_start = 3 + d
    el, ew, ex, ey = [start + i for i in (13, 14, 24, 27)]
    read("l", 1, ew)
    read("w", 1, el, -1)
    read("xp", None, ey)
    read("yp", None, ex, -1)
    assert set(names) == set(actual)
    ctx += [({}, {}) for _ in range(end - rows)]
    for j, a, sg in [(el, "w", -1), (ew, "l", 1)]:
        free = {("aux" + a,): 1}
        ctx[j] = (plus((1, free), (-sg, actual[a])), free)
    for j, a, sg in [(ex, "yp", -1), (ey, "xp", 1)]:
        ctx[j] = ({("aux" + a,): 1}, plus((sg, actual[a])))

    def value(key):
        rep = one
        for a in key:
            rep = multiply(rep, actual[a])
        return rep

    for k, (terms, rhs) in enumerate(equations, start):
        assert terms.get(("PH", "rH"), 0) == -terms.get(("H", "H"), 0)
        block = plus(*[(c, expressions[key]) for key, c in terms.items() if key != ("H", "H")])
        scale = lcm(*(c.denominator for c in block.values()))
        integral = {edge: int(c * scale) for edge, c in block.items()}
        target = plus(*[(c * scale, value(key)) for key, c in terms.items()])
        check_expansion(integral, ctx, target)
        tracks.append((integral, rhs, scale))

    # Combine each pair into one alternating term. The other components are
    # cancelled with equation rows number start + 11, 10, 7, then the path.
    pivots = [(loose_start + i, start + j) for i, j in [(1, 11), (0, 10), (3, 7)]]
    pivots += [(i, rows + i) for i in range(2, loose_start)]
    pivot_product = prod(abs(tracks[k - rows][0][1 if i >= loose_start else 0, i]) for i, k in pivots)
    for first, second, ratio in [(el, ew, (7, 2)), (ex, ey, (1, 2))]:
        common = pivot_product * lcm(*(tracks[k - rows][2] for k in (first, second)))
        for k, r in zip((first, second), ratio):
            block, rhs, scale = tracks[k - rows]
            assert not rhs
            tracks[k - rows] = ({key: a * r * (common // scale) for key, a in block.items()},
                                 None, r * common)
    triples, slots = [], {}
    for k, (block, rhs, scale) in enumerate(tracks, rows):
        if rhs:
            slots[rhs] = [k, scale]
        for (i, j), c in sorted(block.items()):
            assert 0 <= i < rows and i < j
            if j < rows:
                triples.append([c, i, j, k])
            elif j > k:
                triples.append([-c, i, k, j])
    assert len(tracks) == end - rows and set(slots) == {"1", "e0", "t"}
    rebuilt = [dict() for _ in tracks]
    for c, i, j, k in triples:
        rebuilt[k - rows][i, j] = c
        if j >= rows:
            rebuilt[j - rows][i, k] = -c
    assert rebuilt == [block for block, _, _ in tracks]
    assert len({(i, j, k) for _, i, j, k in triples}) == len(triples)
    # Check the entire triangular pattern even before substituting a single row.
    loose = set(range(loose_start, rows))
    for i, k in pivots:
        block = rebuilt[k - rows]
        on_pivot = {k: c for k, c in block.items() if i in k}
        if i >= loose_start:
            coeff = on_pivot[1, i]
            assert on_pivot == {(1, i): coeff, (0, i): (9 if i <= loose_start + 1 else 5) * coeff}
            loose.remove(i)
            assert {r for edge in block for r in edge if r >= loose_start and r != i} <= loose
        else:
            assert on_pivot == {(0, i): 1}
            assert all(r < 2 or i <= r <= min(i + 1, loose_start - 1) for edge in block for r in edge)
    data = {"rank": end, "rows": rows, "slots": slots, "triples": triples}
    if signs:
        data["signs"] = [(start + i, tracks[start + i - rows][2]) for i in (6, 31)]
    return data, pivots, (el, ew, ex, ey)


def lift(data, pivots, shared, sign_lift=None):
    """Check the actual integer corrections on independent values of the path letters."""
    rng = Random(2127)
    draw = lambda: rng.randrange(-50, 51)
    el, ew, ex, ey = shared
    partners = "L Y Zp t p r PJ A rE N G".split()
    high, d = chart(sign_lift is not None)
    loose_start, rows, end = 3 + d, data["rows"], 2 * d + 46
    slopes = range(11)
    for _ in range(20):
        val = {a: draw() for a in partners + high}
        l, w, xp, yp = [draw() for _ in range(4)]
        val["Lp"], val["W"] = (2 * l + 1) * val["Y"], (7 * w + 2) * val["Y"]
        val["q"] *= 2 * C
        val["p"] *= C
        val["r"] = (val["r"] * C - ((LAM0 - 1) // (2 * D5)) * pow(7, -1, C))
        q, p, L, t, fp, z, x, r, R = (val[a] for a in "q p L t fp z x r R".split())
        val["N"] = N = 64 * q * R
        O, T, lam = q * L, 2 * (t + 1), LAM0 + 14 * D5 * r
        f, e, W = C * fp, C * fp + A // 2 * lam, (A - 1) * lam
        K = (C // 2 + 1) * (q + 1) * (q - 1 + lam) // C + z * f + 2 * q * (p - C)
        S = K + L * (q // 2 + x - T) + O * W + R * e + N // 64
        T1 = (q * (8 * (q - 1 + lam) + f) // C + L * (q // 2 - 1 + p // C - 1 - fp)
              + O * W + N // 64 - R * (1 + W))
        sig = S + T1
        Z = (sig + 1) * N + T1 + 1
        cc = 2 * val["cc"] + 1
        Tp, Rp = (2 * xp + 1) * cc, 2 * (N - 1) * Z + 1 - cc + cc * yp
        # Lift by Newton differences of the high polynomial, then add Lagrange bases.
        path = [0] * 11 + [val[a] for a in high]
        def at(i):
            return sum(x * i**j for j, x in enumerate(path))
        for i in slopes:
            poly = {(): 1}
            for j in range(i):
                poly = multiply(poly, {("v",): 1, (): -j})
            diff, rem = divmod(at(i), prod(i - j for j in range(i)))
            assert not rem
            for key, a in poly.items():
                path[len(key)] -= diff * a
        for i, a in enumerate(partners):
            poly = {(): 1}
            for j in slopes:
                if i != j:
                    poly = multiply(poly, {("v",): 1, (): -j})
            for key, u in poly.items():
                path[len(key)] += val[a] * u
        for i, a in enumerate(partners):
            assert at(i) == val[a] * prod(i - j for j in slopes if j != i)
        mat = [(1, 0), (0, 1)] + list(zip([0] + path, path + [0]))
        mat += [(9 * Tp - sig, Tp), (9 * (Z - Rp) - Z, Z - Rp), (draw(), draw())]
        k = O - draw()
        mat += [(5 * k - O, k), (draw(), draw())]
        h = draw()
        mat += [(10 * k - h, k), (10 * h - draw(), h)]
        mat += [(0, 0)] * (data["rank"] - rows)
        mat[el], mat[ew], mat[ex], mat[ey] = (w, 0), (-l, 0), (0, -yp), (0, xp)

        def minor(i, j):
            return mat[i][0] * mat[j][1] - mat[i][1] * mat[j][0]

        def contract():
            out = [0] * data["rank"]
            for c, i, j, k in data["triples"]:
                out[i] += c * minor(j, k)
                out[j] -= c * minor(i, k)
                out[k] += c * minor(i, j)
            return out

        original = contract()
        assert all(not original[k] for k in shared)
        assert all(not original[k] for i, k in pivots), [(i, k, original[k]) for i, k in pivots if original[k]]
        assert any(original[2:rows])
        # Update only the affected components as each ordinary row is set.
        acc = list(original)
        for i, k in pivots:
            coeff = next(c for c, a, j, z in data["triples"] if j == i and z == k and a == (i >= loose_start))
            r, rem = divmod(-acc[i], coeff)
            assert not rem
            mat[k] = (r, 0) if i >= loose_start else (0, -r)
            for c, a, j, z in data["triples"]:
                if z == k:
                    acc[a] += c * minor(j, k)
                    acc[j] -= c * minor(a, k)
            assert not acc[i]
        assert not any(acc[:rows]) and acc[rows:] == original[rows:] and acc == contract()
        if sign_lift:
            for offset, (k, scale) in enumerate(data["signs"]):
                assert mat[k] == (0, 0)
                vals = [draw() for _ in range(4)]
                mat[end + 4 * offset : end + 4 * offset + 4] = sign_lift(vals)
                acc[k] -= scale * sum(t * t for t in vals)
            assert acc == contract() and not any(acc[end:])
    print(f"20 integral lifts, full contraction unchanged on all {end-rows} equations and zero on {rows} rows")
    if sign_lift:
        print("40 quaternion corrections, exact changes only on the two sign components")


if __name__ == "__main__":
    data, pivots, shared = tensor()
    if "--emit" in sys.argv:
        print(json.dumps(data, separators=(",", ":")))
    else:
        print("46 signed variables, 32 quadratics, 39 rows, 65 equation coordinates")
        print("104 generators,", len(data["triples"]), "alternating terms, exact polynomial comparison")
        lift(data, pivots, shared)
        tests()
        blocks()
