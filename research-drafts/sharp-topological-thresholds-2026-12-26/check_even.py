#!/usr/bin/env python3
"""Finite checks for the cubic form and the two charts in Even-Squares.tex."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import prod
from random import Random


VARIABLES = ("e", "t", "z", "w", "zz", "ezz", "p", "g2", "g3", "g")
# The guarded polynomial is (2w - 1)(3w - 1)(e*z**2 + 1 - t).
# Each term specifies its integer coefficient and its tuple of variables.
EQUATIONS = (
    ((1, ("e",)),),
    ((1, ("t",)),),
    ((1, ("zz",)), (-1, ("z", "z"))),
    ((1, ("ezz",)), (-1, ("e", "zz"))),
    ((1, ("p",)), (-1, ("ezz",)), (-1, ()), (1, ("t",))),
    ((1, ("g2",)), (-2, ("w",)), (1, ())),
    ((1, ("g3",)), (-3, ("w",)), (1, ())),
    ((1, ("g",)), (-1, ("g2", "g3"))),
    ((1, ("g", "p")),),
)
INDICES = ("0", "1", *("var_" + name for name in VARIABLES))


def rhs(e, t):
    return (e, t) + (0,) * (len(EQUATIONS) - 2)


def gates(e, t, z, w):
    zz = z * z
    ezz = e * zz
    p = ezz + 1 - t
    g2 = 2 * w - 1
    g3 = 3 * w - 1
    return dict(zip(VARIABLES, (e, t, z, w, zz, ezz, p, g2, g3, g2 * g3)))


def polynomials(values, homogenizer=1):
    return tuple(
        sum(
            coefficient * homogenizer ** (2 - len(monomial))
            * prod(values[variable] for variable in monomial)
            for coefficient, monomial in equation
        )
        for equation in EQUATIONS
    )


def measurement_weights():
    weights = [{(i, j): 1} for i in ("0", "1") for j in ("0", "1")]
    for index in INDICES[2:]:
        weights.extend((
            {(index, "1"): 1}, {("1", index): 1},
            {(index, "0"): 1, ("0", index): -1},
        ))
    for equation in EQUATIONS:
        measurement = Counter()
        for coefficient, monomial in equation:
            names = tuple("var_" + name for name in monomial)
            pair = names + ("0",) * (2 - len(monomial))
            measurement[pair] += coefficient
        weights.append(measurement)
    return weights


def product_rhs(e, t):
    return (1, 0, 0, 1) + (0,) * (3 * len(VARIABLES)) + rhs(e, t)


def cubic(weights):
    form = Counter({("h", "h", "h"): 1, ("a_0", "s_0", "s_0"): 2})
    for j, equation in enumerate(EQUATIONS, 1):
        for coefficient, monomial in equation:
            indices = monomial + ("0",) * (2 - len(monomial))
            pair = tuple("s_" + index for index in indices)
            multiplicity = 2 if pair[0] == pair[1] else 1
            form[tuple(sorted((f"a_{j}", *pair)))] += multiplicity * coefficient
    for s, measurement in enumerate(weights):
        for (i, j), coefficient in measurement.items():
            form[tuple(sorted((f"b_{s}", f"l_{i}", f"d_{j}")))] += coefficient
    return form


def realize_cubic(form):
    """Simulate triple evaluations from each summand's pullbacks."""
    realized = Counter()
    count = 0
    for (i, j, k), value in form.items():
        support = {i, j, k}
        orientation = 1 if value > 0 else -1
        if len(support) == 1:
            # The pullback of the only coordinate on CP^3 is h.
            realized[i, i, i] += abs(value) * orientation
            count += abs(value)
            continue
        if len(support) == 2:
            repeated, single = (i, k) if i == j else (j, i)
            assert value % 2 == 0
            pullbacks = {repeated: ("a", "b"), single: ("c",)}
            copies = abs(value) // 2
        else:
            pullbacks = {i: ("a",), j: ("b",), k: ("c",)}
            copies = abs(value)
        count += copies
        for triple in combinations_with_replacement(sorted(support), 3):
            top_coefficient = sum(
                sorted(term) == ["a", "b", "c"]
                for term in product(*(pullbacks[basis] for basis in triple))
            )
            realized[triple] += copies * orientation * top_coefficient
    return realized, count


def contract(form, x, y):
    values = Counter()
    for triple, coefficient in form.items():
        for first, second, probe in set(permutations(triple)):
            values[probe] += coefficient * x.get(first, 0) * y.get(second, 0)
    return values


def square_factor(values, x0=1):
    return {"h": 1, "s_0": x0, **{f"s_{name}": value for name, value in values.items()}}


def square_target(e, t):
    target = Counter({"h": 1, "a_0": 2})
    target.update({f"a_{j}": 2 * value for j, value in enumerate(rhs(e, t), 1)})
    return target


def rank_two_factors(values):
    rows = [(1, 0), (0, 1), *((values[name], 0) for name in VARIABLES)]
    return rows, list(zip(*rows))


def matrix_product(left, right):
    return [
        [sum(a * b for a, b in zip(row, column)) for column in zip(*right)]
        for row in left
    ]


def make_cup_factors(left, right):
    x, y = {"h": 1}, {"h": 1}
    for idx, (a, b), c, d in zip(INDICES, left, right[0], right[1]):
        x[f"l_{idx}"], y[f"l_{idx}"] = a, b
        y[f"d_{idx}"], x[f"d_{idx}"] = c, d
    return x, y


def product_target(e, t):
    return Counter({"h": 1, **{f"b_{s}": value for s, value in enumerate(product_rhs(e, t))}})


def agrees_modulo(actual, expected, modulus):
    return all((actual[key] - expected[key]) % modulus == 0
               for key in actual.keys() | expected.keys())


def guard_root(modulus):
    two_part = modulus & -modulus
    odd_part = modulus // two_part
    odd_root = pow(2, -1, odd_part)
    two_root = pow(3, -1, two_part)
    adjustment = (two_root - odd_root) * pow(odd_part, -1, two_part) % two_part
    return odd_root + odd_part * adjustment


def check_measurements(form, weights):
    random = Random(20261226)
    basis = sorted({name for triple in form for name in triple})
    for _ in range(120):
        x = {name: random.randint(-5, 5) for name in basis}
        y = {name: random.randint(-5, 5) for name in basis}
        square = contract(form, x, x)
        single = contract(form, x, y)
        values = {name: x[f"s_{name}"] for name in VARIABLES}
        assert square["a_0"] == 2 * x["s_0"] ** 2
        expected = polynomials(values, x["s_0"])
        observed = tuple(square[f"a_{j}"] for j in range(1, len(EQUATIONS) + 1))
        assert observed == tuple(2 * value for value in expected)
        for s, measurement in enumerate(weights):
            expected = sum(
                coefficient * (x[f"l_{i}"] * y[f"d_{j}"] + y[f"l_{i}"] * x[f"d_{j}"])
                for (i, j), coefficient in measurement.items()
            )
            assert expected == single[f"b_{s}"]
    print("120 signed pairs give the prescribed square and product measurements")


def check_witnesses(form):
    good = gates(1, 5, 2, 0)
    assert polynomials(good) == rhs(1, 5)
    for sign in (1, -1):
        signed_values = {name: sign * value for name, value in good.items()}
        factor = square_factor(signed_values, sign)
        assert contract(form, factor, factor) == square_target(1, 5)

    # Change the intermediate product basis by a matrix of determinant -1.
    left, right = rank_two_factors(good)
    gauge = [(0, 1), (1, 2)]
    inverse = [(-2, 1), (1, 0)]
    gauged_left = matrix_product(left, gauge)
    gauged_right = matrix_product(inverse, right)
    assert matrix_product(left, right) == matrix_product(gauged_left, gauged_right)
    x, y = make_cup_factors(gauged_left, gauged_right)
    assert contract(form, x, y) == product_target(1, 5)
    print("the integral witness survives both signs of the square anchor and a change of product basis")

    # At e=1, t=0 the unguarded polynomial is z**2 + 1, positive over Z.
    # Modulo 4, w=1 gives guarded value 2, which disappears on doubling.
    arithmetic_failure = gates(1, 0, 0, 1)
    assert polynomials(arithmetic_failure)[-1] == 2
    factor = square_factor(arithmetic_failure)
    assert agrees_modulo(contract(form, factor, factor), square_target(1, 0), 4)
    print("modulus 4 gives a square witness for which the undoubled polynomial equation fails")

    for modulus in range(2, 130):
        root = guard_root(modulus)
        assert (2 * root - 1) * (3 * root - 1) % modulus == 0
        for e, t in ((1, 0), (1, 5), (2, 3), (-4, -1)):
            values = gates(e, t, 3, root)
            assert all((a - b) % modulus == 0 for a, b in zip(polynomials(values), rhs(e, t)))
            factor = square_factor(values)
            assert agrees_modulo(contract(form, factor, factor), square_target(e, t), modulus)
            x, y = make_cup_factors(*rank_two_factors(values))
            assert agrees_modulo(contract(form, x, y), product_target(e, t), modulus)
    print("both tests pass for four parameter pairs modulo every integer from 2 through 129")


def main():
    weights = measurement_weights()
    form = cubic(weights)
    realized, count = realize_cubic(form)
    assert form == realized
    print(f"the {len(form)} recorded cubic entries agree with {count} signed summands")
    check_measurements(form, weights)
    check_witnesses(form)
    print("all finite checks passed")


if __name__ == "__main__":
    main()
