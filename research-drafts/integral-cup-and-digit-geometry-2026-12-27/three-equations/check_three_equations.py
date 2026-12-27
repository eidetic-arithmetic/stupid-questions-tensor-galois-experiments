"""One Relation from Three Equations. Reproduce with leancap-run python3 -B ...
Pass --emit for the integral triple list of the Three-Digits test instance.
"""
from fractions import Fraction as Fr
from itertools import combinations
import json
from math import lcm, prod
from random import Random
import sys

from sympy import Matrix
from check_carry import check_expansion, multiply, plus, slope
from check_three_digits import A, BETA, C, D5, LAM0, front
from check_quaternion_rows import I, J, K

PARTNERS = "L N Zp t p r PJ A rE G".split()
HIGH = "q fp x z R Lp W J PE E D cc".split()
SLOPES = range(len(PARTNERS))
DEN = [prod(k - i for i in SLOPES if i != k) for k in SLOPES]
D = len(PARTNERS) + len(HIGH)
YROW = 3 + D
FREE = YROW + 1
ROWS = FREE + 6
START = ROWS + D + 5
END = START + 32
EL, EW, EX, EY, V1, V2, V3 = SHARED = [START + i for i in (13, 14, 24, 27, 10, 11, 17)]
ONE = {(): 1}


def mono(*names):
    return tuple(sorted(names))


def tensor():
    assert D5 % DEN[5] == 0 and DEN[8] % 13 and (D, ROWS, START, END) == (22, 32, 59, 91)
    names, equations = front()
    omitted = set("i j k s1 s2 s3".split())
    for i in (6, 31):
        pol, rhs = equations[i]
        assert not rhs
        equations[i] = ({m: -c for m, c in pol.items() if not omitted.intersection(m)}, rhs)
    # Use unscaled first two residuals. Remove the two additive X's by subtraction.
    for i in (10, 11):
        pol, rhs = equations[i]
        assert not rhs
        equations[i] = ({m: Fr(c, C) for m, c in pol.items()}, rhs)
    equations[27] = (plus((1, equations[27][0]), (-2, equations[17][0])), None)
    assert all("Z" not in m for m in equations[27][0])
    basis = [{(f"b{i}",): 1} for i in range(D)]
    ctx = [(ONE, {}), ({}, ONE)] + list(zip([{}] + basis, basis + [{}]))
    ctx.append(({("Y",): 1}, {("Y",): 1}))
    first = lambda i: {(1, i): -1}
    second = lambda i: {(0, i): 1}
    expr = {(): {(0, 1): 1}, ("Y",): second(YROW)}
    actual = {"Y": {("Y",): 1}}
    tracks = [({(0, 1): 1}, "1", 1)]

    def glue(eq):
        check_expansion(eq, ctx, {})
        tracks.append((eq, None, 1))

    glue(first(2))
    for j in range(D):
        glue(plus((1, second(j + 2)), (-1, first(j + 3))))
    glue(second(D + 2))
    glue(plus((1, second(YROW)), (-1, first(YROW))))
    forms = {a: {len(PARTNERS) + j: 1} for j, a in enumerate(HIGH)}
    for i, a in enumerate(PARTNERS):
        forms[a] = {j: Fr(i**j, DEN[i]) for j in range(D) if i**j}
    for a, terms in forms.items():
        expr[a,] = plus(*[(c, second(j + 2)) for j, c in terms.items()])
        actual[a] = plus(*[(c, basis[j]) for j, c in terms.items()])

    def quad(i, j):
        i, j = sorted((i, j))
        return {(2 + i - k, 3 + j + k): -1 for k in range(1 + min(i, D - 1 - j))}

    needed = set().union(*(set(eq) for eq, _ in equations))
    for a, b in (m for m in needed if len(m) == 2):
        if a in forms and b in forms:
            expr[a, b] = plus(*[
                (c * e, quad(i, j)) for i, c in forms[a].items() for j, e in forms[b].items()
            ])

    def read(a, k, row, sign=1):
        actual[a] = {(a,): 1}
        expr[a,] = plus((sign, slope(k, first(row), second(row))))
        if k is None:
            expr[mono(a, "cc")] = {(2 + D, row): sign}
        elif k == 1:
            expr[mono(a, "Y")] = {(YROW, row): sign}
        else:
            expr[mono(a, PARTNERS[k])] = {
                (j + 2, row): Fr(sign * k**j, DEN[k]) for j in range(D + 1) if k**j
            }

    for a, b, i, j in [("Tp", "Rp", None, 8), ("kp", "u", 2, 3),
                       ("ee", "O", 4, 5), ("rJ", "eta", 6, 7)]:
        read(a, i, len(ctx))
        read(b, j, len(ctx))
        r = actual[a] if i is None else plus((1, actual[b]), (-1, actual[a]))
        ctx.append((plus((j, r), (-1, actual[b])), r))
    row = len(ctx)
    read("H", 9, row)
    p, h, t = [{(a,): 1} for a in ("PH", "H", "rH")]
    ctx.extend([(plus((9, p), (-1, h)), p), (plus((9, h), (-1, t)), h)])
    glue(plus((1, slope(9, first(row), second(row))), (-1, second(row + 1))))
    actual["PH"], actual["rH"] = p, t
    expr["PH",], expr["rH",] = second(row), slope(9, first(row + 1), second(row + 1))
    expr["PH", "rH"] = {(row, row + 1): 1}
    assert len(ctx) == ROWS and len(tracks) == START - ROWS
    ctx.extend([({}, {}) for _ in range(END - ROWS)])
    for j, a, k, sign in [(EW, "l", 1, 1), (EL, "w", 1, -1),
                          (EY, "xp", None, 1), (EX, "yp", None, -1)]:
        read(a, k, j, sign)
        free = {("aux" + a,): 1}
        if k is None:
            ctx[j] = (free, plus((sign, actual[a])))
        else:
            ctx[j] = (plus((1, free), (-sign, actual[a])), free)
    assert set(names) - omitted - {"sig", "Z"} == set(actual)
    for j in (V1, V2, V3):
        ctx[j] = ({(f"x{j}",): 1}, {(f"y{j}",): 1})

    def eval_poly(terms):
        parts = []
        for key, c in terms.items():
            term = ONE
            for a in key:
                term = multiply(term, actual[a])
            parts.append((c, term))
        return plus(*parts)

    # Use three parallel row readings as the coefficients of a cross product.
    pn = {(j + 2,): Fr(1, DEN[1]) for j in range(D + 1)}
    unit = {(0,): 1, (1,): 1}
    reads = [plus((BETA, {(YROW,): 1}), (-1, unit)), plus((1, pn), (-1, unit)), unit]
    hvals = [plus((BETA, actual["Y"]), (-1, ONE)), plus((1, actual["N"]), (-1, ONE)), ONE]
    trio = [V1, V2, V3]
    extras = {}
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        extras[trio[i]] = plus((1, {(a, trio[k]): c for (a,), c in reads[j].items()}),
                                (-1, {(a, trio[j]): c for (a,), c in reads[k].items()}))
    residuals = []
    for v, (pol, rhs) in enumerate(equations, START):
        assert pol.get(("PH", "rH"), 0) == -pol.get(("H", "H"), 0)
        rest = {key: c for key, c in pol.items() if not {"sig", "Z"}.intersection(key)}
        assert rest == pol or v in trio
        ordinary = plus(*[(c, expr[key]) for key, c in rest.items() if key != ("H", "H")])
        check_expansion(ordinary, ctx, eval_poly(rest))
        block = plus((1, ordinary), (1, extras.get(v, {})))
        if v in trio:
            residuals.append((v, eval_poly(rest)))
        tracks.append((block, rhs, 1))

    # Check the weighted sum cancels both formal letters in the arithmetic list.
    hn = [{("N", "N"): 1, (): -1}, {("N",): 1, (): -1}, ONE]
    assert not plus(*[(1, multiply(hn[i], {m: c for m, c in equations[v - START][0].items()
                                           if {"sig", "Z"}.intersection(m)}))
                      for i, v in enumerate(trio)])
    # Compare cross-product readings for completely arbitrary entries, including both columns.
    b = [plus((1, ctx[k][1]), (-1, ctx[k][0])) for k in trio]
    shifts = []
    for i, (v, f) in enumerate(residuals):
        j, k = (i + 1) % 3, (i + 2) % 3
        shift = plus((1, multiply(hvals[j], b[k])), (-1, multiply(hvals[k], b[j])))
        check_expansion(tracks[v - ROWS][0], ctx, plus((1, f), (1, shift)))
        shifts.append(shift)
    assert not plus(*[(1, multiply(hh, zz)) for hh, zz in zip(hvals, shifts)])

    def scale(k):
        return lcm(*(c.denominator for c in tracks[k - ROWS][0].values()))

    pivots = [(FREE + 2, START + 7)] + [(i, ROWS + i) for i in range(2, YROW + 1)]
    common = lcm(*(scale(k) for k in SHARED))
    for i, k in pivots:
        edge = 1 if i >= YROW else 0
        common *= abs(int(scale(k) * tracks[k - ROWS][0][edge, i]))
    for k in range(ROWS, END):
        factor = common * {EL: 7, EW: 2, EY: 2}.get(k, 1) if k in SHARED else scale(k)
        block, rhs, _ = tracks[k - ROWS]
        assert factor % scale(k) == 0 and (not rhs or k not in SHARED)
        tracks[k - ROWS] = ({key: int(c * factor) for key, c in block.items()}, rhs, factor)
    triples, slots = [], {}
    for k, (block, rhs, factor) in enumerate(tracks, ROWS):
        if rhs:
            slots[rhs] = [k, factor]
        for (i, j), c in sorted(block.items()):
            assert 0 <= i < ROWS and i < j
            if j < ROWS:
                triples.append([c, i, j, k])
            elif j > k:
                triples.append([-c, i, k, j])
    rebuilt = [dict() for _ in tracks]
    for c, i, j, k in triples:
        rebuilt[k - ROWS][i, j] = c
        if j >= ROWS:
            rebuilt[j - ROWS][i, k] = -c
    assert rebuilt == [block for block, _, _ in tracks] and set(slots) == {"1", "e0", "t"}
    signs = []
    for n, k in enumerate([START + 6, START + 31]):
        factor = tracks[k - ROWS][2]
        signs.append((k, factor))
        for i, mat in [(0, I), (1, J), (k, K)]:
            for a, b in combinations(range(4), 2):
                if mat[b, a]:
                    triples.append([factor * int(mat[b, a]), i, END + 4*n + a, END + 4*n + b])
    assert len({(i, j, k) for _, i, j, k in triples}) == len(triples)
    assert all(0 <= i < j < k < END + 8 for _, i, j, k in triples)
    return {"rank": END + 8, "rows": ROWS, "slots": slots, "triples": triples, "signs": signs}, pivots


def lift(data, pivots):
    rng = Random(27994)
    draw = lambda: rng.randrange(-40, 41)
    for _ in range(20):
        val = {a: draw() for a in PARTNERS + HIGH}
        l, w, xp, yp = [draw() for _ in range(4)]
        yp *= 2
        val["q"] *= 2 * C
        val["p"] *= C
        val["r"] = (val["r"] * C - ((LAM0 - 1) // (2 * D5)) * pow(7, -1, C))
        q, p, L, t, fp, z, x, r, R = (val[a] for a in "q p L t fp z x r R".split())
        # The fractional denominators have all been cleared in the form.
        # Force beta | N^2 on the test, with Y and the two product rows recomputed.
        val["R"] *= BETA
        R = val["R"]
        val["N"] = N = 64 * q * R
        val["Y"] = N**2 // BETA
        val["Lp"], val["W"] = (2 * l + 1) * val["Y"], (7 * w + 2) * val["Y"]
        O, T, lam = q * L, 2 * (t + 1), LAM0 + 14 * D5 * r
        f, e, W = C * fp, C * fp + A // 2 * lam, (A - 1) * lam
        digit = (C // 2 + 1) * (q + 1) * (q - 1 + lam) // C + z * f + 2 * q * (p - C)
        S = digit + L * (q // 2 + x - T) + O * W + R * e + N // 64
        T1 = (q * (8 * (q - 1 + lam) + f) // C + L * (q // 2 - 1 + p // C - 1 - fp)
              + O * W + N // 64 - R * (1 + W))
        sig = S + T1
        Z = (sig + 1) * N + T1 + 1
        kp = draw()
        val["J"] = (N - 1) * Z + 1 + (val["Zp"] - 2) * kp
        cc = 2 * val["cc"] + 1
        Tp, Rp = (2 * xp + 1) * cc, 2 * (N - 1) * Z + 1 - cc + cc * yp
        # Lift by Newton differences of the high polynomial, then add Lagrange bases.
        path = [0] * len(PARTNERS) + [val[a] for a in HIGH]
        def at(i):
            return sum(x * i**j for j, x in enumerate(path))
        for i in SLOPES:
            poly = {(): 1}
            for j in range(i):
                poly = multiply(poly, {("v",): 1, (): -j})
            diff, rem = divmod(at(i), prod(i - j for j in range(i)))
            assert not rem
            for key, a in poly.items():
                path[len(key)] -= diff * a
        for i, a in enumerate(PARTNERS):
            poly = {(): 1}
            for j in SLOPES:
                if i != j:
                    poly = multiply(poly, {("v",): 1, (): -j})
            for key, u in poly.items():
                path[len(key)] += val[a] * u
        for i, a in enumerate(PARTNERS):
            assert at(i) == val[a] * prod(i - j for j in SLOPES if j != i)
        mat = [(1, 0), (0, 1)] + list(zip([0] + path, path + [0]))

        mat.append((val["Y"], val["Y"]))
        other = draw()
        mat.extend([(8 * Tp - Rp, Tp), (2 * other - kp, other)])
        k = O - draw()
        mat.extend([(5 * k - O, k), (draw(), draw())])
        h = draw()
        mat.extend([(9 * k - h, k), (9 * h - draw(), h)])
        mat.extend([(0, 0)] * (data["rank"] - ROWS))
        mat[EL], mat[EW] = (w, 0), (-l, 0)
        mat[EX], mat[EY] = (draw(), -yp), (8 * xp - yp // 2, xp)
        d = 4 * (2 * xp - mat[EY][0])
        mat[V1], mat[V2], mat[V3] = ((N + 1) * sig - Z, 0), (sig, 0), (d, d)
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
        assert all(not original[k] for k in SHARED)
        assert all(not original[k] for i, k in pivots), [(i, k, original[k]) for i, k in pivots if original[k]]
        assert any(original[2:ROWS])
        # Update only the affected components as each ordinary row is set.
        acc = list(original)
        for i, k in pivots:
            coeff = next(c for c, a, j, z in data["triples"] if j == i and z == k and a == (i >= YROW))
            r, rem = divmod(-acc[i], coeff)
            assert not rem
            mat[k] = (r, 0) if i >= YROW else (0, -r)
            for c, a, j, z in data["triples"]:
                if z == k:
                    acc[a] += c * minor(j, k)
                    acc[j] -= c * minor(a, k)
            assert not acc[i]
        assert not any(acc[:ROWS]) and acc[ROWS:] == original[ROWS:] and acc == contract()
        for offset, (k, scale) in enumerate(data["signs"]):
            assert mat[k] == (0, 0)
            vals = [draw() for _ in range(4)]
            mat[END + 4 * offset : END + 4 * offset + 4] = list(zip(vals, map(int, -K * Matrix(vals))))
            acc[k] -= scale * sum(t * t for t in vals)
        assert acc == contract() and not any(acc[END:])
    print("20 integral lifts, all seven shared equations, all 32 rows and 40 quaternion corrections")


if __name__ == "__main__":
    data, pivots = tensor()
    if "--emit" in sys.argv:
        print(json.dumps(data, separators=(",", ":")))
    else:
        print("cross product and weighted relation checked over the polynomial ring")
        print("32 rows, 59 equation coordinates and eight sign coordinates")
        print(data["rank"], "generators,", len(data["triples"]), "terms, exact polynomial comparison")
        lift(data, pivots)
