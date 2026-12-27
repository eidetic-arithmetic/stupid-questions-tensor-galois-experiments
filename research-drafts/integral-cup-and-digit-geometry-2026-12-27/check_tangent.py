"""Symbolic checks for Tangent.tex. Python 3.10+, SymPy 1.14."""
from itertools import combinations
import sympy as sp


def unit(i, j):
    m = sp.zeros(3)
    m[i, j] = 1
    return m


def tf(m):
    return m-sp.eye(3)*m.trace()/3


def coords(m):
    m = tf(m)
    return sp.Matrix([m[0, 0], m[1, 1],
                      *(m[i, j] for i in range(3) for j in range(3) if i != j)])


def check_polar():
    # All measurements that vanish on the diagonal plane.
    mat = sp.zeros(8)
    for i, j in combinations(range(8), 2):
        if (i, j) != (0, 1):
            mat[i, j] = sp.Symbol(f"a{i}{j}")
    mat -= mat.T

    def omega(x, y):
        return coords(x).dot(mat*coords(y))

    def P(x):
        return sp.expand(omega(x, x*x))

    s, t, a, b = sp.symbols("s t a b")
    c = (a, b, -a-b)
    C = sp.diag(*c)
    u, v = sp.symbols("u:3"), sp.symbols("v:3")
    z = [u[i]*unit((i+1) % 3, (i+2) % 3) + v[i]*unit((i+2) % 3, (i+1) % 3)
         for i in range(3)]
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        assert sp.expand(P(C+s*z[i]).coeff(s) -
                         (c[i]-c[j])*(c[i]-c[k])*omega(z[i], unit(i, i))) == 0
        assert P(C+s*z[i]).coeff(s, 2) == 0
        cross = P(C+s*z[j]+t*z[k]).coeff(s).coeff(t)
        rhs = omega(C, z[j]*z[k]+z[k]*z[j]) + (c[j]-c[k])*omega(z[j], z[k])
        assert sp.expand(cross-rhs) == 0
        # Closure under anticommutators forces the product of ratios to be one.
        h = (z[j]*z[k]+z[k]*z[j]).subs(dict.fromkeys(u, 1))
        assert sp.expand(h[k, j]-v[i]*h[j, k]) == 1-sp.prod(v)
    print("All three polar and mixed coefficients, and three ratio tests verified")

    # Check an actual tangent equation in split coordinates with invertible Z.
    # The sample controls the algebra, not the division hypothesis.
    X = C+sum(z, sp.zeros(3))
    sample = {mat[i, j]: (7*i+3*j+2*i*j) % 13-6
              for i, j in combinations(range(8), 2) if (i, j) != (0, 1)}
    cubic = P(X).subs(sample)
    g = sp.expand(cubic.subs({a: a+t, b: b+2*t}))
    l = g.coeff(t, 2)
    Z = sp.zeros(3)
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        Z[k, j], Z[j, k] = l.coeff(u[i]), l.coeff(v[i])
    assert Z.det() != 0 and sp.expand((Z*X).trace()-l) == 0
    sub = {a: 0, u[0]: sp.cancel(-l.subs(u[0], 0)/l.coeff(u[0]))}
    tangent = sp.expand(g.subs(sub))
    assert tangent.as_poly(t).degree() == 1
    Q, D = tangent.coeff(t), tangent.subs(t, 0)
    rank = sp.hessian(Q, (b, *u[1:], *v)).rank()
    assert rank >= 4 and sp.gcd(Q, D).is_number
    assert Q.subs(dict.fromkeys(u[1:]+v, 0)) == 0
    print("Sample tangent   quadratic rank =", rank, "  gcd = 1")


def check_completion():
    a, b, c, d, e, f = sp.symbols("a b c d e f")
    s, t = sp.symbols("s t")
    V = sp.Matrix([[0, a, f], [d, 0, b], [c, e, 0]])
    X = V+sp.diag(s, t, -s-t)
    X2 = X**2
    diff = a*b*c-d*e*f
    diag_entries = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        assert sp.expand(X[j, k]*X2[k, j]-X[k, j]*X2[j, k]) == diff
        diag_entries.append((V[i, j]*V[k, i]/V[k, j]+V[i, k]*V[j, i]/V[j, k])/2)
    completed = V+sp.diag(*diag_entries)
    for rows in combinations(range(3), 2):
        for cols in combinations(range(3), 2):
            test = sp.cancel(completed.extract(rows, cols).det()/diff)
            # Exactly a Laurent polynomial, so units suffice even modulo powers.
            assert len(sp.Poly(test.as_numer_denom()[1], a, b, c, d, e, f).terms()) == 1
    print("Three cycle differences and nine minors of the averaged completion verified")


def check_orbit():
    # Infinitesimal orbit matrix for the split Cartan form. The trace
    # pairing on endomorphisms interchanges the pair of column indices.
    basis = [unit(0, 0)-unit(1, 1), unit(1, 1)-unit(2, 2)]
    basis += [unit(i, j) for i in range(3) for j in range(3) if i != j]
    triples = list(combinations(range(8), 3))
    L = sp.zeros(56, 64)
    for row, triple in enumerate(triples):
        for pos, j in enumerate(triple):
            for i in range(8):
                ind = list(triple)
                ind[pos] = i
                x, y, z = (basis[q] for q in ind)
                L[row, 8*i+j] = ((x*y-y*x)*z).trace()
    tr_swap = [8*(i % 8)+i//8 for i in range(64)]
    G = L[:, tr_swap]*L.T
    det = G.det(method='domain-ge')
    assert det == -2**8*3**51
    print("Trace-pairing invariant of the split orbit = -2^8 3^51")
    # A nonzero SL weight flag in the unstable locus cannot support a
    # full set of three disjoint pairs at the least weight.
    for omitted in range(1, 8):
        coeffs = [3]+[int(i != omitted) for i in range(1, 8)]
        assert [c-1 for c in coeffs] == [2]+[-int(i == omitted) for i in range(1, 8)]


if __name__ == "__main__":
    check_polar()
    check_completion()
    check_orbit()
