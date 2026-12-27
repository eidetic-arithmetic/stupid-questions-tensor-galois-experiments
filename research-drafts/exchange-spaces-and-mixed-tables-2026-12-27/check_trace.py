"""Checks for Real-Trace.tex. Exact integer parts use SymPy for Phi_n only."""
from cmath import exp, phase
from collections import Counter
from math import gcd, pi, prod, sqrt

from sympy import Poly, cyclotomic_poly, symbols


def residue(x, q):
    return exp(2j*pi*(x % q)/q)


def phase_factor(t):
    return (2-t)/(2-t.conjugate())


def orbits(q):
    unused = {x for x in range(q) if gcd(x, q) == 1}
    while unused:
        points = [min(unused)]
        unused.remove(points[0])
        for x in points:
            for y in (2*x % q, 3*x % q):
                if y in unused:
                    unused.remove(y)
                    points.append(y)
        yield sorted(points)


def polynomial(points, q):
    # Coefficients in ascending order in Z[X]/(X^q-1).
    v = [1]+[0]*(q-1)
    for h in points:
        v = [2*v[i]-v[(i-h) % q] for i in range(q)]
    return v


def reduce_phi(v, phi):
    w = v[:]
    for j in range(len(w)-len(phi), -1, -1):
        a = w[j+len(phi)-1]
        if a:
            for i, c in enumerate(phi):
                w[j+i] -= a*c
    return w[:len(phi)-1]


def check_cyclotomic():
    t = symbols("t")
    total = good = mod = 0
    for q in range(1, 122):
        if gcd(q, 6) > 1:
            continue
        phi = list(map(int, reversed(Poly(cyclotomic_poly(q, t), t).all_coeffs())))
        assert phi[-1] == 1
        for points in orbits(q):
            total += 1
            reflected = {(-x) % q for x in points} == set(points)
            good += reflected
            v = polynomial(points, q)
            w = [v[-i % q] for i in range(q)]
            a = reduce_phi(v, phi)
            assert any(a)
            assert (a == reduce_phi(w, phi)) == reflected
            # All roots of unity of Q(zeta_q), q odd, are ±zeta_q^i.
            compatible = False
            for i in range(q):
                b = reduce_phi(w[-i:]+w[:-i], phi)
                if a == b or a == [-x for x in b]:
                    compatible = True
                    break
            assert compatible == reflected
            if q == 23:
                # Send the selected point at the start of the orbit to 2.
                # The relative exponents are the subgroup H in either case.
                H = {pow(2, i, 23) for i in range(11)}
                assert {points[0]*a % 23 for a in H} == set(points)
                assert pow(2, 23, 47) == 1
                assert prod(2-pow(2, a, 47) for a in H) % 47 == 0
                assert prod(2-pow(2, 23-a, 47) for a in H) % 47 != 0
                counts = Counter((x-y) % 23 for x in points for y in points)
                assert all(counts[j] == (5 if j else 11) for j in range(23))
                mod += 1
    print(f"Exact through order 121: {total} primitive orbits, {good} conjugation invariant")
    print(f"Exact at order 23: {mod} orbits, reduction modulo 47 and difference counts")


def curl(P, Q, f):
    """Solve v[x]*u[Q[x]]/(u[x]*v[P[x]]) = f[x] on a spanning tree."""
    n = len(P)
    assert sorted(P) == sorted(Q) == list(range(n))
    assert all(P[Q[x]] == Q[P[x]] for x in range(n))
    # Variable u[y] has exponent -1 at y and +1 at invQ[y].
    # Variable v[y] has exponent +1 at y and -1 at invP[y].
    adj = [[] for _ in P]
    for x in range(n):
        for i, y, sign in [(0, Q[x], 1), (1, P[x], -1)]:
            adj[x].append((y, i, y, sign))
            adj[y].append((x, i, y, -sign))
    parent = {0: None}
    queue = [0]
    for x in queue:
        for y, i, j, sign in adj[x]:
            if y not in parent:
                parent[y] = (x, i, j, -sign)
                queue.append(y)
    assert len(queue) == n
    # Add arguments rather than multiplying entries down a long tree.
    r = [phase(z) for z in f]
    u, v = A = [[1.0+0j]*n for _ in range(2)]
    for x in reversed(queue[1:]):
        y, i, j, sign = parent[x]
        A[i][j] = exp(1j*sign*r[x])
        r[y] += r[x]
    assert max(abs(v[x]*u[Q[x]]-f[x]*u[x]*v[P[x]]) for x in range(n)) < 1e-9
    return u, v


def dilation(T, P, Q):
    return (sum(abs(T[P[i]]-z**2) > 1e-9 for i, z in enumerate(T)),
            sum(abs(T[Q[i]]-z**3) > 1e-9 for i, z in enumerate(T)))


def unit_models():
    dims = []
    for j in range(1, 6):
        q = 5**j
        points, = list(orbits(q))
        assert len(points) == 4*5**(j-1)
        assert {(-a) % q for a in points} == set(points)
        pos = {a: i for i, a in enumerate(points)}
        P = [pos[2*a % q] for a in points]
        Q = [pos[3*a % q] for a in points]
        T = [residue(a, q) for a in points]
        assert dilation(T, P, Q) == (0, 0)
        curl(P, Q, [phase_factor(z) for z in T])
        for l in range(1, min(12, q//5)):
            assert abs(sum(z**l for z in T)) < 1e-9
        dims.append(len(points))
    print(f"Numerical phases and moments on exact orbit permutations: {dims}")


def gap_models():
    dims = []
    for k in [1, 2, 3, 11, 23, 73, 123]:
        n = 11*k
        # Quotient by (11k,0) and (-8,1).
        P, Q = [[(x+d) % n for x in range(n)] for d in (1, 8)]
        T = [residue(pow(2, x, 23), 23) for x in range(n)]
        assert dilation(T, P, Q) == (0, 0)
        f = [phase_factor(z) for z in T]
        eta = exp(-1j*phase(prod(f))/n)
        u, v = curl(P, Q, [eta*z for z in f])
        error = max(abs(v[x]*u[Q[x]]*(2-z.conjugate())-u[x]*v[P[x]]*(2-z))
                    for x, z in enumerate(T))
        assert 0 < error <= 3*pi/n + 1e-9
        assert abs(abs(sum(T).imag/n)-sqrt(23)/22) < 1e-12
        dims.append(n)
    print(f"Numerical norm bound and trace gap on eleven points: {dims}")

def seams():
    from math import cos, sin
    trials = []
    for m in (2, 3, 5, 9, 16, 23, 31, 63):
        n, q = m*m, 1000003
        T = [residue(pow(2, i, q)*pow(3, j, q), q) for i in range(m) for j in range(m)]
        P = [(x+m) % n for x in range(n)]
        Q = [x+1 if x % m != m-1 else x+1-m for x in range(n)]
        assert max(dilation(T, P, Q)) <= m
        a = -phase(prod(phase_factor(z) for z in T[3:]))/6
        r = 2*cos(a)-sqrt(max(0, 1-4*sin(a)**2))
        z = 2-r*exp(1j*a)
        assert abs(abs(z)-1) < 1e-12
        T[:3] = [z]*3
        curl(P, Q, [phase_factor(t) for t in T])
        assert max(dilation(T, P, Q)) <= m+6
        trials.append(m)
    print(f"Numerical three-entry adjustment, two rank bounds, m in {trials}")


if __name__ == "__main__":
    assert __debug__
    check_cyclotomic()
    unit_models()
    gap_models()
    seams()
    print("All checks passed")
