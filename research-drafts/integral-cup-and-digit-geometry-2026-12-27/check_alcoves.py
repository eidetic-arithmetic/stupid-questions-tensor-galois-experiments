"""Exact finite checks for One Slope, Every Number of Trees.

The endpoint metrics, holding of the gap vector, and contact graph
distances are checked by enumeration. Long runs use exact finite
positive length tails. No approximation to a limiting normal is used.
"""
from collections import deque
from itertools import combinations, product
from random import Random


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def project(z):
    """Projection to P* multiplied by m to avoid denominators."""
    return tuple(len(z)*a-sum(z) for a in z)


def norm(x):
    return sum(a*a for a in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check_endpoint():
    pairs = bits = 0
    for d in range(3, 9):
        m = d-1
        indicators = [a for a in product(range(2), repeat=d) if sum(a) < m]
        for a in indicators:
            for p in range(d):
                x = list(range(3, d+3))
                q = sum(x)-x[p]
                y = dot(a, x)
                x[p] += q
                h = dot(a, x)
                assert 0 <= h < sum(x) and (h >= q) == a[p]
                assert h-a[p]*q == y
                bits += 1
        for i, j in combinations(indicators, 2):
            a = sub(i, j)
            # m times the coordinate gap in v.
            z = tuple(sum(a)-m*t for t in a)
            assert norm(z)-sum(z)**2 == m*(m*sum(abs(v) for v in a)-sum(a)**2)
            if sum(i) == sum(j):
                assert (norm(z) == 2*m*m) == (sum(abs(v) for v in a) == 2)
            pairs += 1
    print("endpoint bits, unordered pairs", bits, pairs)


def check_freeze():
    stable = costs = 0
    for d in range(2, 7):
        for sums in product(range(-1, 2), repeat=d):
            if max(sums)-min(sums) != 1:
                continue
            for bits in product(range(2), repeat=d):
                changes = [(a-b, e-f) for (a, e), (b, f) in
                           combinations(zip(sums, bits), 2)]
                if all(a*(a-e) == 0 for a, e in changes):
                    assert all(a == e for a, e in changes)
                    stable += 1
    # Test the drop for generators of piecewise linear convex functions.
    for S, A, e in product(range(-10, 11), range(-10, 11), range(-1, 2)):
        for t in range(-22, 23):
            def pos(value):
                return max(0, value-t)
            diff = pos(S-e)+pos(S)-pos(S-A)-pos(S+A-e)
            assert diff <= 0 and (A*(A-e) != 0 or diff == 0)
            costs += 1
    print("frozen two-level lists, convex costs", stable, costs)


def inside(z, bounds):
    return all(z[j]-z[i] <= b for (i, j), b in bounds.items())


def wall_graphs():
    rng = Random(28122026)
    regions = paths = simplices = 0
    for m in range(2, 6):
        # Every prescribed region contains the alcove z_1 >= ... >= z_m
        # with z_1-z_m <= 1.
        for _ in range(32):
            bounds = {(i, j): rng.randint(int(i > j), 3)
                      for i in range(m) for j in range(m) if i != j}
            vertices = [z+(0,) for z in product(range(-3, 4), repeat=m-1)
                        if inside(z+(0,), bounds)]
            regions += 1
            for residue in range(m):
                points = [project(z) for z in vertices if sum(z) % m == residue]
                assert points
                graph = {p: [] for p in points}
                for x, y in combinations(points, 2):
                    if norm(sub(x, y)) == 2*m*m:
                        graph[x].append(y)
                        graph[y].append(x)
                for x in points:
                    todo, dist = deque([x]), {x: 0}
                    while todo:
                        v = todo.popleft()
                        for w in graph[v]:
                            if w not in dist:
                                dist[w] = dist[v]+1
                                todo.append(w)
                    assert len(dist) == len(points)
                    for w in points:
                        assert 2*m*dist[w] == sum(map(abs, sub(w, x)))
                        paths += 1
            for j in range(m):
                smallest = [z for z in vertices if sum(z) % m == j and
                            norm(project(z)) == m*j*(m-j)]
                assert smallest
                for z in smallest:
                    assert max(z)-min(z) <= 1
                    simplices += 1
    print("regions, ordered contact paths, shortest lifts", regions, paths, simplices)


def check_markers():
    rng = Random(271226)
    W = 180
    checked = overlaps = 0
    for m in range(2, 7):
        order = [i for p in product(range(m), repeat=2) if p[0] != p[1] for i in p]
        moves = (order*W)[:W]
        slots, missing = list(range(1, m+1)), 0
        assignments, p = [], []
        for a in moves:
            p.append(missing)
            assignments.append(tuple(slots))
            missing, slots[a] = slots[a], missing
        k = [n+12 for n in range(W)]
        x, q, h = [None]*(W+1), [0]*W, [0]*(W+1)
        x[W] = [rng.randrange(20, 100) for _ in range(m+1)]
        h[W] = sum(x[W])//2
        bounds = {(i, j): rng.randint(int(i > j), 3)
                  for i in range(m) for j in range(m) if i != j}
        j = []
        for n in range(W):
            pair = (moves[n-1], moves[n])
            j.append(bounds[pair] if n % 3 == 0 and pair in bounds else k[n]//2)
        for n in reversed(range(W)):
            x[n] = list(x[n+1])
            q[n] = sum(x[n])-x[n][p[n]]
            x[n][p[n]] += k[n]*q[n]
            h[n] = j[n]*q[n]+h[n+1]
        anchors = [tuple(int(i < a) for i in range(m)) for a in range(m)]
        samples = anchors+[z for _ in range(1000)
                           if inside(z := tuple(rng.randrange(-1, 2) for _ in range(m)),
                                     bounds)]
        for n in range(35, W-3):
            at_least_one = False
            for z in samples:
                assert inside(z, bounds)
                def new_height(t):
                    # A separate v-coordinate dot product checks the displacement.
                    u = project(z)
                    gap = [u[moves[t-1]]]*(m+1)
                    for i, a in enumerate(assignments[t]):
                        gap[a] = u[i]
                    D = dot(gap, [sum(x[t])-a for a in x[t]])
                    assert D % m == 0
                    return h[t]+D//m
                y = new_height(n)
                assert 0 <= y < sum(x[n])
                cnt = min(k[n], y//q[n])
                assert cnt == j[n]+z[moves[n-1]]-z[moves[n]]
                assert y-cnt*q[n] == new_height(n+1)
                if z in anchors and q[n] <= y < x[n][p[n]]:
                    at_least_one = True
                checked += 1
            assert at_least_one
            overlaps += 1
    print("marker orbit steps, overlaps witnessed", checked, overlaps)


def check_ideals():
    orders = pairs = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        subsets = list(product(range(2), repeat=n))
        for mask in range(1 << len(edges)):
            rel = {e for i, e in enumerate(edges) if (mask >> i) & 1}
            if any((a, d) not in rel for a, b in rel for c, d in rel if b == c):
                continue
            orders += 1
            ideals = [z for z in subsets if all(z[a] >= z[b] for a, b in rel)]
            for a, b in product(ideals, repeat=2):
                x, y = a+(n-sum(a), 0), b+(n-sum(b), 0)
                m = n+2
                assert sum(x) == sum(y) == n
                q, remainder = divmod(norm(sub(project(x), project(y))), m*m)
                assert remainder == 0
                distance = q-(sum(a)-sum(b))**2
                assert distance == sum(abs(i-j) for i, j in zip(a, b))
                assert (distance == sum(b)-sum(a)) == all(i <= j for i, j in zip(a, b))
                pairs += 1
    print("naturally labeled partial orders, ideal pairs", orders, pairs)


def figure():
    print(r"\begin{tikzpicture}[x=.58cm,y=.58cm,line cap=round,font=\small]")
    domains = [
        lambda i, j: 0 <= j <= i <= 5,
        lambda i, j: 0 <= i <= 5 and 0 <= j <= 4 and -1 <= i-j <= 3,
        lambda i, j: 0 <= i <= 7 and 0 <= j <= 1]
    colors = ["ink", "sea", "rust"]
    for center, domain in zip((2.5, 9.8, 18.7), domains):
        pts = [(i, j) for i, j in product(range(8), repeat=2) if domain(i, j)]
        xs = [i-j/2 for i, j in pts]
        cx = (min(xs)+max(xs))/2
        cy = max(j for _, j in pts)/2
        counts = [0]*3

        def pt(i, j):
            return f"({i-j/2-cx+center:.2f},{(j-cy)*.75**.5:.4f})"

        for shifts, style in [([(1, 0), (0, 1), (1, 1)], "ink!35,line width=.5pt"),
                              ([(1, -1), (1, 2), (2, 1)], "ink,line width=1pt")]:
            for i, j in pts:
                if style.startswith("ink,") and (i+j) % 3:
                    continue
                for a, b in shifts:
                    if domain(i+a, j+b):
                        print(rf"\draw[{style}] {pt(i,j)}--{pt(i+a,j+b)};")
        for i, j in pts:
            index = (-i-j) % 3
            counts[index] += 1
            print(rf"\fill[{colors[index]}] {pt(i,j)} circle (2.65pt);")
        label = ",".join(r"{\color{"+c+"}"+str(u)+"}" for c, u in zip(colors, counts))
        print(r"\node at ("+str(center)+r",-2.9) {$("+label+r")$};")
    print(r"\end{tikzpicture}")

if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--figure"]:
        figure()
        sys.exit()
    assert __debug__
    check_endpoint()
    check_freeze()
    wall_graphs()
    check_markers()
    check_ideals()
