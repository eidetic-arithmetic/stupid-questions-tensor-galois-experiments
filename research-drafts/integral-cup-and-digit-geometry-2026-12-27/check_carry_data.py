"""Independent contraction checker, no generator imports. Pass --sample PATH to check the rank-111 sample instead."""

import json
import sys
from pathlib import Path
from math import prod, factorial
from itertools import combinations_with_replacement

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(50000)


def verify(uniform):
    dat = json.loads(
        Path(__file__).with_name("carry.json").read_text()
        if uniform
        else Path(sys.argv[2]).read_text()
    )
    rank, m = (114, 43) if uniform else (111, 42)
    assert (dat["rank"], dat["rows"]) == (rank, m)
    assert dat["slots"] == (
        {"1": [43, 1], "t": [79, 17280], "beta": [78, 3628800], "e0": [85, 471844800]}
        if uniform
        else {"1": [42, 1], "t": [77, 17280], "e0": [82, 14400]}
    )
    triples = dat["triples"]
    assert (
        len(triples)
        == len({tuple(t[1:]) for t in triples})
        == (4870 if uniform else 4626)
    )
    start = m + 35
    shared = start + 15 + 2 * uniform
    check = [{} for _ in range(m, start)]
    mat = [{} for _ in range(rank)]
    for coeff, i, j, k in triples:
        assert type(coeff) == int and coeff != 0 and 0 <= i < j < k < rank and i < m
        assert j < m or (j, k) == (shared, shared + 1)
        if k < start:
            check[k - m][i, j] = coeff
        mat[i][j, k] = coeff
        mat[j][i, k] = -coeff
        mat[k][i, j] = coeff
    expected = (
        [{(0, 1): 1}, {(1, 2): -1}]
        + [{(0, k): 1, (1, k + 1): 1} for k in range(2, 33)]
        + [{(0, 33): 1}, {(0, m - 2): 10, (1, m - 2): 1, (0, m - 1): -1}]
    )
    assert check == expected
    # Rank lower bound by modular reduction.
    pivots = {}
    prime = 1000003
    for vec in mat:
        row = {k: v % prime for k, v in vec.items() if v % prime}
        while row:
            pos = min(row)
            if pos not in pivots:
                inv = pow(row[pos], -1, prime)
                pivots[pos] = {k: v * inv % prime for k, v in row.items()}
                break
            a = row[pos]
            for k, v in pivots[pos].items():
                z = (row.get(k, 0) - a * v) % prime
                if z:
                    row[k] = z
                else:
                    row.pop(k, None)
    assert len(pivots) == rank
    print("Contraction rank", len(pivots), "ambient rank", rank, flush=True)
    scales = [0] * rank

    def test(args):
        if uniform:
            beta, t, u, d, b, p, *rest = args
        else:
            beta = 4096**625
            t, u, d, p, *rest = args
        (
            r,
            q,
            L,
            ec,
            ep,
            i,
            j,
            k,
            x,
            z,
            K,
            O,
            R,
            sig,
            N,
            Z,
            Y,
            l,
            w,
            kp,
            Lp,
            W,
            A,
            Zp,
            cc,
            J,
            PJ,
            PE,
            PH,
            rJ,
            rE,
            rH,
            xp,
            yp,
            Tp,
            E,
            G,
            Rp,
            H,
            eta,
            D,
            s1,
            s2,
            s3,
            al,
            aw,
        ) = rest
        nodes = [beta if uniform else L, Y, Zp, rE, t, p, O, PJ, A, N, G]
        a = [0] * 11
        if uniform:
            a += [32767 * ec - 8192 * r, 32767 * ec, b, q, L, i, j, k, x, z]
        else:
            a += [ec, r, d, q, i, j, k, x, z, R]
        a += [Lp, W, J, PE, E, D, s1, s2, s3, cc]
        assert len(a) == 31

        def evaluate(arg):
            return sum(co * arg**j for j, co in enumerate(a))

        req = [
            value * prod(j - h for h in range(11) if h != j)
            for j, value in enumerate(nodes)
        ]
        # Progressive interpolation on the nodes, retaining independently prescribed high coefficients.
        pol = [1]
        for curr, goal in enumerate(req):
            rem = goal - evaluate(curr)
            assert rem % factorial(curr) == 0
            for u0, co in enumerate(pol):
                a[u0] += co * (rem // factorial(curr))
            pol = [x - curr * y for x, y in zip([0] + pol, pol + [0])]
        assert all(evaluate(j) == v for j, v in enumerate(req))
        rows = [(1, 0), (0, 1)] + list(zip([0] + a, a + [0]))
        rows += [
            (9 * xp - sig, xp),
            (9 * yp - Z, yp),
            (2 * Tp - kp, Tp),
            (3 * u - 4 * Rp, u - Rp),
            (5 * K - 6 * ep, K - ep),
            (7 * eta - 8 * rJ, eta - rJ),
        ]
        if uniform:
            rows.append((d, R))
        rows += [(10 * PH - H, PH), (10 * H - rH, H)]
        assert len(rows) == m
        rows += [(0, 0)] * (rank - m)
        rows[shared] = (w + al, al)
        rows[shared + 1] = (-l + aw, aw)
        # sparse contraction
        actual = [0] * rank
        for c1, i1, j1, k1 in triples:
            xi, yi = rows[i1]
            xj, yj = rows[j1]
            if k1 in (shared, shared + 1):
                xk, yk = rows[k1]
                actual[i1] += c1 * (xj * yk - yj * xk)
                actual[j1] += c1 * (xk * yi - yk * xi)
            actual[k1] += c1 * (xi * yj - yi * xj)
        assert actual[m:start] == [1] + [0] * 34
        if al == aw == 0:
            assert not any(actual[1:m])
            assert actual[0] == factorial(9) * (-7 * w * (Lp - Y) + 2 * l * (W - 2 * Y))
        a, c, kap = 4096, 32768, 262144
        lam = 2 * r + 1
        e = ec + 2048 * lam
        W0 = 4095 * lam
        g = x - 2 * t - p
        S4 = q + 4 * (g + q * W0 + L * e + O * K)
        T4 = q * 2 + 4 * (
            O * L - 1 - (d - 1) * (ec - 1) + q * W0 + O - L * (1 + W0) + R * ec
        )
        X = (N - 1) * Z
        U1 = 52 * Lp + 2
        F = 13 * rE + 1
        C = 2 * cc + 1
        want = ([beta] if uniform else []) + [t, d - 1 - 1155 * (4 * t + 1) * (2 * u + 1)]
        want += [b - beta * d, p - b * b] if uniform else [p - (beta * d) ** 2]
        want += [
            q - 1 - (p - 1) * lam,
            L - q * q,
            e - (p - a) * ep,
            4 * (e**2 + z**2) + i**2 + j**2 + k * (k + 1) - 16 * a * a * lam**2,
            z - x * x,
            c * (K - z * ec) - (4 * a + 1) * (q + 1) * (q - 1 + lam),
            p * O - kap * q * L,
            R - 8 * L**2 + q * O,
            (4 * sig - S4 - T4) * (c - 1) - 4 * a * (O * (L - q) - R * lam),
            N - 64 * O * L,
            (c - 1) * (4 * (Z - (sig + 1) * N - sig - 1) + S4),
            beta * Y - N**2,
            Lp - (2 * l + 1) * Y,
            W - (7 * w + 2) * Y,
            A - U1 * (52 * W + 1),
            Zp - U1 * (A - U1),
            J - X - 1 - (Zp - 2) * kp,
            PE - A * E,
            PE**2 - 4 * E**2 + 4 - 4 * F**2,
            PJ + rJ - Zp * J,
            PJ * rJ - J**2 + 1,
            PH + rH - G * H,
            PH * rH - H**2 + 1,
            Tp - C * (2 * xp + 1),
            E - 2 * C * Tp,
            G - A - (2 - A) * F,
            Rp - 2 * X - 1 + C - C * yp,
            H - C - Rp * F,
            3 * W * C - 2 * (W**2 - 1) - (2 * A - 5) * eta,
            D - Lp * J,
            J**2 - 4 * (C - D) ** 2 - 1 - s1**2 - s2**2 - s3 * (s3 + 1),
        ]
        assert len(want) == rank - start
        for h, value in enumerate(want, start):
            if not scales[h] and value:
                assert actual[h] % value == 0, (h, actual[h], value, args)
                scales[h] = actual[h] // value
                assert scales[h] > 0
            assert actual[h] == value * scales[h], (h, value, scales[h], actual[h])

    nv = 50 + 2 * uniform
    count = 0
    for i, j in combinations_with_replacement(range(nv + 1), 2):
        a = [0] * (nv + 1)
        a[i] += 1
        a[j] += 1
        test(a[1:])
        count += 1
    assert all(scales[start:])
    assert scales[shared : shared + 2] == [7 * factorial(9), 2 * factorial(9)]
    assert all(scales[h] == v for p, (h, v) in dat["slots"].items() if p != "1")
    print(
        "Rank",
        rank,
        "passed",
        count,
        "contraction points, all setup equations and target scales verified",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    assert len(sys.argv) == 1 or (len(sys.argv) == 3 and sys.argv[1] == "--sample")
    verify(len(sys.argv) == 1)
