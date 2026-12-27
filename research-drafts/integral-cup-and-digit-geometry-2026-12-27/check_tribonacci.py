"""Exact checks for The Shifts That Split a Plane. Python standard library.

Numbers are integer triples in the basis 1, beta, beta^2, often with a
common denominator declared in the calling function. Root comparisons use
rational isolating intervals. Only the optional TikZ coordinates use floats.
"""
from collections import Counter
from itertools import product
from math import sqrt
from sys import argv


ZERO = (0, 0, 0)
ONE = (1, 0, 0)
BETA = (0, 1, 0)
ALPHA = (-1, -1, 1)
A = (2, -1, 0)
B = (0, 2, -1)
C = (2, 1, -1)
D = (1, -2, 1)
TWO_A0 = (-3, 0, 1)  # 2a, a=L-1
TWO_L = (-1, 0, 1)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def scale(n, x):
    return tuple(n*a for a in x)


def step(x):
    a, b, c = x
    return c, a+c, b+c


def mult(x, y):
    a, b, c = x
    return add(scale(a, y), add(scale(b, step(y)), scale(c, step(step(y)))))


def conjugate_product(x):
    """Norm(x)/x, from the characteristic polynomial."""
    tr = lambda v: 3*v[0]+v[1]+3*v[2]
    y = mult(x, x)
    return add(sub(y, scale(tr(x), x)), ((tr(x)**2-tr(y))//2, 0, 0))


def norm(x):
    a, b, c = mult(x, conjugate_product(x))
    assert b == c == 0
    return a


DEN = 10**18
LO = 1839286755214161132


def poly(t, d):
    return t**3-d*t*t-d*d*t-d**3


assert poly(LO, DEN) < 0 < poly(LO+1, DEN)


def bounds(x, l=LO, d=DEN):
    a, b, c = x
    low = a*d*d+b*l*d+c*l*l
    return (low+min(0, b*d)+min(0, c*(2*l+1)),
            low+max(0, b*d)+max(0, c*(2*l+1)))


def sign(x):
    if x == ZERO:
        return 0
    l, d = LO, DEN
    while True:
        lo, hi = bounds(x, l, d)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        d *= 2
        l = l*2 + int(poly(l*2+1, d) < 0)


def lower(x):
    return bounds(x)[0]


def magnitude(x):
    return scale(sign(x), x)


def advance(h, denominator):
    y = step(h)
    return sub(y, scale(denominator, ONE)) if sign(
        sub(scale(2, y), scale(denominator, TWO_L))) >= 0 else y


def table():
    heights = sorted((x for x in product(range(-12, 13), repeat=3)
                      if sign(x) > 0 and sign(sub(TWO_L, scale(2, x))) > 0
                      and sign(sub(scale(16, x), (norm(x), 0, 0))) > 0),
                     key=lower)
    assert len(heights) == 16
    assert [heights[i-1] for i in (3, 5, 7, 10)] == [A, B, C, D]
    print("row, triple, positive distance successors below one, height successor")
    for i, x in enumerate(heights, 1):
        possible = [magnitude(sub(step(x), (bit, 0, 0))) for bit in (0, 1)]
        succ = [heights.index(y)+1 for y in possible
                if y != ZERO and sign(sub(y, ONE)) < 0] if i <= 12 else "-"
        print(i, x, succ, heights.index(advance(x, 1))+1)


def pairs():
    assert step(ALPHA) == ONE and step(A) == B and step(B) == ALPHA
    assert add(A, B) == C and sub(ONE, B) == D
    # Twice the two endpoints of I. All operations stay in Z[beta].
    left, right = add(TWO_A0, scale(2, A)), scale(2, ALPHA)
    maps = [(3, BETA, "010", "100"), (4, (1, 2, 0), "0101", "1010"),
            (3, (1, 1, 0), "011", "101")]
    ends = []
    for length, t, dl, du in maps:
        for x in (left, right):
            h = add(x, scale(2, t))
            for _ in range(length):
                h = mult(h, ALPHA)
            ends.append(h)
            y = add(h, scale(2, B))
            for expected, expected2 in zip(dl, du):
                assert advance(h, 2) == sub(step(h), (2*int(expected), 0, 0))
                assert advance(y, 2) == sub(step(y), (2*int(expected2), 0, 0))
                h, y = advance(h, 2), advance(y, 2)
            assert sorted([h, y], key=lower) == [x, add(x, scale(2, B))]
        print("return", length, "paired digits", dl, du)
    assert ends[0] == left and ends[-1] == right
    assert all(sign(sub(b, a)) > 0 for a, b in zip(ends, ends[1:]))
    assert all(sign(sub(scale(1000, x), (2*lo, 0, 0))) > 0 and
               sign(sub((2*hi, 0, 0), scale(1000, x))) > 0
               for x, (lo, hi) in zip(ends[1:-1],
                                      [(382, 384), (439, 441), (456, 457), (512, 514)]))
    t = ONE
    for _ in range(4):
        t = advance(t, 2)
    assert t == ONE
    times = []
    for s in (1, -1):
        for x in [A, B, C, D]:
            u, v = ONE, add(ONE, scale(2*s, x))
            if sign(sub(v, TWO_A0)) < 0 or sign(sub(v, TWO_L)) >= 0:
                continue
            count = 0
            while u != v:
                u, v = advance(u, 2), advance(v, 2)
                count += 1
                assert count <= 9
            times.append(count)
    assert times == [9, 5, 9, 5, 2]
    print("half-unit meeting times", times)

def residue(x, den):
    return tuple(a % den for a in x)


def fixed_cosets(n):
    u = ONE
    for i in range(n):
        u = step(u)
    x = sub(u, ONE)
    Dn = abs(norm(x))
    t = conjugate_product(x)
    basis = [t, step(t), step(step(t))]
    queue, known = [ZERO], {ZERO}
    for a in queue:
        for v in basis:
            y = residue(add(a, v), Dn)
            if y not in known:
                known.add(y)
                queue.append(y)
    assert len(known) == Dn
    return Dn, known


def ceil_cubic(x, den):
    """Ceiling of x/den in the real field embedding."""
    lo, hi = bounds(x)
    div = DEN*DEN*den
    t = -(-lo//div)
    if -(-hi//div) != t and sign(sub(x, (t*den, 0, 0))) > 0:
        t += 1
    return t


def core_counts(n):
    """Enumerate periodic heights for all n-fixed cosets, without pair coding.

    Their conjugates have modulus <4, hence absolute coefficients <=12
    by the trace argument, now for rational coefficients. For each choice
    of the last two coordinates the interval [a,L) allows just one first
    coordinate lifting a prescribed residue. In a finite functional graph
    remove all vertices not on cycles. The surviving heights count the
    distinct eventual-coincidence classes in each coset.
    """
    den, cosets = fixed_cosets(n)
    graph = {}
    for x, y, z in cosets:
        for v in range(y-12*den, 12*den+1, den):
            for w in range(z-12*den, 12*den+1, den):
                k = ceil_cubic((-3*den-2*x, -2*v, den-2*w), 2*den)
                u = x+den*k
                if abs(u) > 12*den:
                    continue
                h = u, v, w
                if sign(sub(scale(16*den**2, h), (norm(h), 0, 0))) <= 0:
                    continue
                graph[h] = advance(h, den)
    vertices = set(graph)
    while True:
        nxt = {graph[x] for x in vertices} & vertices
        if nxt == vertices:
            break
        vertices = nxt
    sizes = Counter(residue(x, den) for x in vertices)
    assert set(sizes) == cosets and sizes[ZERO] == 3
    assert den % 2 == 0 and sizes[residue(scale(den//2, TWO_L), den)] == 3
    del sizes[ZERO]  # zero joins its three classes in the actual plane
    histogram = Counter(sizes.values())
    histogram[1] += 1
    assert set(histogram) <= {1, 2, 3} and histogram[3] == 1
    return den, histogram


def zeta():
    # Negative logarithmic derivative of 1-2t^3-t^4.
    tr = [4, 0, 0, 6, 4]
    print("n, fixed cosets, one component, two components, three components")
    for n in range(1, 11):
        if n >= 5:
            tr.append(2*tr[n-3]+tr[n-4])
        total, hist = core_counts(n)
        assert hist[2] == tr[n]-6*(n % 3 == 0)
        print(n, total, *(hist[i] for i in (1, 2, 3)))


def figure():
    """Compare K and its conjugate arc, using a polyline only for plotting."""
    beta = LO / DEN
    c = (1-beta)/2 + 1j*sqrt(1/beta - (1-beta)**2/4)
    s, r = c**3, c**4
    p, q = r/(1-s), -c*c
    assert abs(2*s-r-1) < 1e-12
    points = [0, 1]
    for _ in range(4):
        points = ([s*z for z in points[:-1]]
                  + [1-s+r*z for z in reversed(points[1:])]
                  + [1-s+s*z for z in points])

    def xy(z):
        return f"({z.real:.6f},{z.imag:.6f})"

    def path(points):
        return "\n".join(" -- ".join(map(xy, points[j:j+3])) +
                         (" --" if j+3 < len(points) else "")
                         for j in range(0, len(points), 3))

    print(r"% Reproduce with python3 -B check_tribonacci.py --figure")
    print(r"\def\smallarc{" + path(points) + "}")

    def draw(start, vector, options):
        u, v = vector.real, vector.imag
        print(fr"\begin{{scope}}[cm={{{u:.7f},{v:.7f},{-v:.7f},{u:.7f},{xy(start)}}}]")
        print(fr"\draw[{options}] \smallarc;")
        print(r"\end{scope}")

    def tri(start, vector, width):
        for color, a, b in zip(colors, [0, 1-s, 1-s], [s, r, s]):
            draw(start+vector*a, vector*b, f"{color},line width={width}pt")

    # The two adjoining tiles, Messaoudi's six arcs.
    colors = "sea", "rust", "ink"
    pieces = [(0, 1), (1+c, c), (s, c*c), (-c, 1),
              (0, c), (c+c*c, c*c)]
    print(r"\begin{tikzpicture}[line join=round,line cap=round,font=\small]")
    print(r"\begin{scope}[scale=3.34]")
    print(r"\def\border{")
    start = p
    for i, (offset, scale) in enumerate(pieces):
        assert abs(start - offset-scale*([p, q][i % 2])) < 1e-12
        start = offset+scale*([q, p][i % 2])
        u, v = scale*(q-p), offset+scale*p
        print(path([v+u*z for z in (points[::-1] if i % 2 else points)][:-1]) + " --")
    assert abs(start-p) < 1e-12
    print(r"cycle}")
    print(r"\filldraw[draw=ink!55,fill=sea!9,line width=.38pt] \border;")
    print(fr"\begin{{scope}}[shift={{{xy(c)}}}]")
    print(r"\filldraw[draw=ink!55,fill=ink!9,line width=.38pt] \border;")
    print(r"\end{scope}")
    tri(p, q-p, 1.05)
    print(r"\node[ink] at (.10,.04) {$E$};")
    print(r"\node[ink] at (-.33,.72) {$E+c$};")
    print(r"\end{scope}")
    # The same first-level pieces distinguished on both sides.
    print(r"\begin{scope}[shift={(3.28,0)}]")
    width = 7.6
    a, b = beta/(beta**3-1), 1/beta
    branches = [(3, beta), (4, 2*beta+1), (3, beta+1)]
    for d in range(1, 4):
        for w in product(range(3), repeat=d):
            lo, hi = a, b
            for i in reversed(w):
                n, t = branches[i]
                lo, hi = (lo+t)/beta**n, (hi+t)/beta**n
            x, y = width*(lo-a)/(b-a), width*(hi-a)/(b-a)
            h = 3.26-.32*d
            if d == 1:
                print(fr"\node[{colors[w[0]]}] at ({(x+y)/2:.5f},3.36)"
                      fr" {{$f_{w[0]}(I)$}};")
            print(fr"\draw[{colors[w[0]]},line cap=butt,line width={4-d}pt]"
                  fr" ({x:.6f},{h:.2f}) -- ({y:.6f},{h:.2f});")
    tri(.36j, width, 1.3)
    for x, y, i in [(1.15, -.24, 0), (3.8, 1.55, 1), (6.5, .99, 2)]:
        print(fr"\node[{colors[i]}] at ({x},{y}) {{$g_{i}(X)$}};")
    print(r"\end{scope}")
    print(r"\end{tikzpicture}")

if __name__ == "__main__":
    assert __debug__
    if argv[1:] == ["--figure"]:
        figure()
    else:
        table()
        pairs()
        zeta()
