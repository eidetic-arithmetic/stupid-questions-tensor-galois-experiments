"""Generate and verify the alternating form of Carry.tex. Python 3.10+, SymPy.

With --emit write the coefficient-independent instance as compact JSON.
Rows of the two-column matrix come first, then one coordinate per track.
A quadruple [c,i,j,k] means c times the wedge of dual coordinates i,j,k.
The target is zero except for the four indicated entries. Indices start at 0.
"""
from collections import Counter, defaultdict, deque
import json
from math import comb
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

    a = 4096
    # Use two witness positions in the specialized coefficient check.
    # Neither the paths nor their proof depend on the number of positions.
    beta = a**(5**4)
    if uniform:
        beta, c2 = var('beta c2')
        add(beta, target='beta')
    t, u, b, c, p = var('t u b c p')
    add(t, target='t')
    add(b-1-7*(2*t+1)*(2*u+1), c-b*b)
    if uniform:
        add(p-c2*c2, c2-beta*c)
    else:
        add(p-(beta**2)*c*c)
    r, q, L = var('r q L')
    lam = 2*r+1
    add(q-1-(p-1)*lam, L-q*q)
    ec, ee, i, j, k = var('ec ee i j k')
    e = ec+(a//2)*lam
    x, f, z, K = var('x f z K')
    g = x-t-p
    add(e-(p-a)*ee, target='e0')
    add(4*(e*e+z*z)+i*i+j*j+k*(k+1)-L)
    add(f-x*x, z-f*f, 2*K-2*z*ec-(q+1)*(q-1+lam))
    Q, U, V, s, T, N = var('Q U V sig T N')
    R = Q*L
    S = s-T
    add(Q-L*L, U-q*(b-1), V-p*L,
        S-e-q*g-L*K-(a-1)*Q*lam-R,
        2*T-2*(q-1-(a-1)*lam)-2*q*(q-1)+2*U*ec-q*(V-2*L)-2*(a-1)*Q*lam-R,
        N-V*Q)
    Z, X, Y = var('Z X Y')
    add(Z-(S+T+1)*N-T-1, X-(N-1)*Z, beta*Y-N*N)
    assert len(names) == 26+2*uniform and len(rows) == 20+2*uniform

    l, w, kp, Lp, W, Up, A, Zp, cc, J = var('l w kp Lp W Up A Zp cc J')
    C, B = 2*cc+1, 2*X+1
    add(Lp-(2*l+1)*Y, W-(7*w+2)*Y, Up-4*X*Lp-2, A-Up*(4*W+1),
        Zp-Up*(A-Up), J-X-1-(Zp-2)*kp)
    PJ, PE, PH, rJ, rE, rH = var('PJ PE PH rJ rE rH')
    F = 4*rE+1
    xp, yp, Tp, E, G, Rp, H = var('xp yp Tp E G Rp H')
    add(PE-A*E, PE*PE-4*E*E+4-4*F*F)
    add(PJ+rJ-Zp*J, PJ*rJ-J*J+1, PH+rH-G*H, PH*rH-H*H+1)
    add(Tp-C*(2*xp+1), E-2*C*Tp, G-A-(2-A)*F, Rp-C*yp, H-C-(B-C+Rp)*F)
    eta, D, s1, s2, s3 = var('eta D s1 s2 s3')
    add(3*W*C-2*(W*W-1)-(2*A-5)*eta, D-Lp*J,
        J*J-4*(C-D)**2-1-s1*s1-s2*s2-s3*(s3+1))
    n = len(names)
    assert n == 54+2*uniform and len(set(names)) == n
    assert len(rows) == 40+2*uniform
    out = []
    syms = symbols(' '.join(names))
    for f, target in rows:
        terms = {}
        for indices, coeff in Poly(f, *syms).terms():
            assert sum(indices) <= 2
            key = tuple(sorted(a for a, d in zip(names, indices) for _ in range(d)))
            terms[key] = int(coeff)
        out.append((terms, target))
    return names, out


def monomial(a, b):
    return None if a is None or b is None else tuple(sorted((a, b)))


def chart(names):
    anchors = ['cc A t PJ Zp N'.split(), 'G p ec rE L Y'.split()]
    paths = [s.split() for s in ['xp sig', 'yp Z', 'Tp l', 'T w', 'PH H rH',
                                  'u eta kp rJ', 'U ee K Rp']]
    present = sum(anchors+paths, [])
    assert len(set(present)) == len(present)
    anchors[0][3:3] = [s for s in names if s not in present]
    rows = [(1, None), (None, 1)]
    for i, seq in enumerate(anchors+paths):
        if i < 2:
            seq = [None]+seq+[None]
        rows.extend(zip(seq, seq[1:]))
    assert len(rows) == len(names)-3
    return rows


def setup(rows):
    """Use the first occurrence of each name as its value."""
    first, tracks = {}, [({(0, 1): 1}, '1')]
    for j, row in enumerate(rows[2:], 2):
        for a, expr in zip(row, [{(1, j): -1}, {(0, j): 1}]):
            if a is None:
                tracks.append((expr, None))
            elif a in first:
                tracks.append(({**expr, **{k: -v for k, v in first[a].items()}}, None))
            else:
                first[a] = expr
    return first, tracks


def products(rows):
    """Build sums of minors by integer telescoping from zero."""
    graph = defaultdict(list)
    for j in range(2, len(rows)):
        v, w = rows[j]
        for i in range(2, j):
            a, b = rows[i]
            top, bot = monomial(a, w), monomial(b, v)
            graph[bot].append((top, (i, j), 1))
            graph[top].append((bot, (i, j), -1))
    found = {None: {}}
    todo = deque([None])
    while todo:
        src = todo.popleft()
        for dst, edge, sign in graph[src]:
            if dst not in found:
                found[dst] = {**found[src], edge: sign}
                todo.append(dst)
    return found


def expand(row, rows):
    """Independent coefficient calculation after the substitution of rows."""
    result = Counter()
    for (i, j), c in row.items():
        assert 0 <= i < j < len(rows)
        a, b = rows[i]
        v, w = rows[j]
        for h, pair in [(c, (a, w)), (-c, (b, v))]:
            if None not in pair:
                result[tuple(sorted(s for s in pair if s != 1))] += h
    return {k: v for k, v in result.items() if v}


def check_setup(rows, initial, first):
    """Check the linear kernel on independent entries before substitution."""
    assert initial[0] == ({(0, 1): 1}, '1')
    free = {next(iter(block)) for block in first.values()}
    all_slots = {(i, j) for i in (0, 1) for j in range(2, len(rows))}
    fixed = set()
    for block, rhs in initial[1:]:
        assert rhs is None and set(block) <= all_slots
        key, = set(block)-free
        assert abs(block[key]) == 1 and key not in fixed
        fixed.add(key)
        assert not expand(block, rows)
    assert free.isdisjoint(fixed) and free | fixed == all_slots


def construct(uniform):
    names, equations = system(uniform)
    rows = chart(names)
    first, tracks = setup(rows)
    assert set(first) == set(names)
    check_setup(rows, tracks, first)
    initial = len(tracks)
    prod = products(rows)
    expressions = {(): {(0, 1): 1}, **{(k,): v for k, v in first.items()}}
    expressions.update(prod)
    i = rows.index(('PH', 'H'))
    assert rows[i+1] == ('H', 'rH')
    # The only non-individual product is PH*rH-H^2, a single minor.
    joint = monomial('PH', 'rH')
    square = monomial('H', 'H')
    for terms, rhs in equations:
        assert terms.get(joint, 0) == -terms.get(square, 0)
        block = Counter()
        for mon, c in terms.items():
            if mon == square:
                continue
            expr = {(i, i+1): 1} if mon == joint else expressions[mon]
            for edge, scale in expr.items():
                block[edge] += c*scale
        block = {edge: c for edge, c in block.items() if c}
        assert expand(block, rows) == terms
        tracks.append((block, rhs))

    m, rank = len(rows), len(rows)+len(tracks)
    assert rank == 136+6*uniform and initial == 45+2*uniform
    triples, slots = [], {}
    for k, (block, rhs) in enumerate(tracks, m):
        if rhs:
            assert rhs not in slots
            slots[rhs] = k
        for (i, j), c in sorted(block.items()):
            assert 0 <= i < j < m <= k < rank and c
            triples.append([c, i, j, k])
    assert set(slots) == ({'1', 't', 'beta', 'e0'} if uniform else {'1', 't', 'e0'})
    assert len(set(tuple(t[1:]) for t in triples)) == len(triples)
    # Recover every track just from the serialized tensor.
    tensor = {'rank': rank, 'rows': m, 'slots': slots, 'triples': triples}
    rebuilt = [dict() for _ in tracks]
    for c, i, j, k in (json.loads(json.dumps(tensor))['triples'] if uniform else triples):
        rebuilt[k-m][i, j] = c
    assert rebuilt == [b for b, _ in tracks]
    return tensor


def carries():
    # For a fast example use M=31 and one witness, P=(t-z_1)^2.
    # This already separates the relevant powers (31>5*5).
    a, M, b = 4096, 31, 2**12
    beta = a**M
    p = beta**2*b**4
    q = p**M
    lam = (q-1)//(p-1)

    def coeff(v):
        return 4*(v**(M-2)-v**(M-7)+v**(M-12))+v**5

    def encoded(v):
        return coeff(v)+(a//2)*((v**M-1)//(v-1))

    e = encoded(p)
    assert (e-encoded(a))%(p-a) == 0
    L, Q, R = q**2, q**4, q**6
    U, V, N = q*(b-1), p*L, p*R
    T = q-1-(a-1)*lam+q*(q-1)-U*coeff(p)+q*(V//2-L)+(a-1)*Q*lam+R//2
    for t in [1, 2]:
        assert (b-1)%(7*(2*t+1)) == 0
        for digit in [t, t+1]:
            g = digit*p**5
            z = (t+p+g)**4
            assert 4*(e*e+z*z) < L
            K = z*coeff(p)+(q+1)*(q-1+lam)//2
            assert (K//q)%p == p//2+24*(t-digit)**2
            S = e+q*g+L*K+(a-1)*Q*lam+R
            Z = (S+T+1)*N+T+1
            X, Y = (N-1)*Z, N*N//beta
            assert 0 < S < N and 0 < T < N and X >= 3*Y >= 768
            assert X%3 == 0 and (Y.bit_length()-1)%3 == 0
            assert Y.bit_count() == 1
            tau = S.bit_count()+T.bit_count()-(S+T).bit_count()
            assert X.bit_count() == 2*(N.bit_length()-1)-tau
            assert (tau == 12*M) == (digit == t)
            assert (X.bit_count() >= Y.bit_length()-1) == (digit == t)


def lucas(A, n):
    u, v = 0, 1
    for _ in range(n):
        u, v = v, A*v-u
    return u, 2*v-A*u


def pell():
    for A in [-14, -10, 10, 14]:
        B = 3
        C, _ = lucas(A, B)
        m = 2*B*C
        E, double = lucas(A, m)
        F = double//2
        assert F%4 == 1 and F%C == 1
        assert E%(4*C*C) == 2*C*C
        assert (A*E)**2-4*E**2+4 == 4*F**2
        G = A+(2-A)*F
        H, root = lucas(G, B)
        assert (H-C-(B-C)*F)%(C*F) == 0
        assert (G*H)**2-4*H**2+4 == root**2
        assert (3*(2**B)*C-2*(2**(2*B)-1))%(2*A-5) == 0

    # Quotient calculation with smaller parameters than the main theorem.
    for X in [21, 42]:
        B, Y = 2*X+1, 2**X.bit_count()
        W = 2**B
        V = 4*W
        L = (V+1)**(2*X)//(V**X)
        assert (W//Y)%7 == 2 and L%(2*Y) == Y and L%V == comb(2*X, X)
        U = 4*X*L+2
        A, Z = U*(V+1), U*U*V
        C, _ = lucas(A, B)
        J, _ = lucas(Z, X+1)
        assert 2*abs(C-L*J) < J and (J-X-1)%(Z-2) == 0
        assert (3*W*C-2*(W*W-1))%(2*A-5) == 0


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    if sys.argv[1:] == ['--emit']:
        print(json.dumps(construct(True), separators=(',', ':')))
        return
    assert len(sys.argv) == 1
    for uniform in [False, True]:
        data = construct(uniform)
        print('variables', 54+2*uniform, 'equations', 40+2*uniform,
              'rows', data['rows'], 'tracks', data['rank']-data['rows'],
              'rank', data['rank'], 'triples', len(data['triples']))
        if uniform:
            print('uniform target', data['slots'])
    print('all setup pivots and normalized coefficients checked')
    carries()
    pell()
    print('four carry evaluations, four signed Pell tests, two quotients checked')


if __name__ == '__main__':
    main()
