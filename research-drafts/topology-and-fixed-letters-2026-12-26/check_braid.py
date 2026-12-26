"""Verify all longitudes directly by the Artin braid action in U_3 and U_5.

Uses only Python 3.10+ and check_manifold.py. Matrices are stored minus
the identity, in strict upper triangular coordinates (indexed from zero).
"""
from collections import Counter
from random import Random

from check_manifold import TINY, TINY_V


def mul(A, B):
    """Product (1+A)(1+B) minus 1."""
    C = Counter(A)
    C.update(B)
    for (i,j), a in A.items():
        for (k,l), b in B.items():
            if j == k:
                C[i,l] += a*b
    return {pos:c for pos,c in C.items() if c}


def inv(A):
    neg = {pos:-a for pos,a in A.items()}
    B = {}
    for _ in range(4):
        temp = Counter(neg)
        for (i,j), a in neg.items():
            for (k,l), b in B.items():
                if j == k:
                    temp[i,l] += a*b
        B = {p:x for p,x in temp.items() if x}
    assert not mul(A,B) and not mul(B,A)
    return B


def inverse_word(w):
    return [-j for j in reversed(w)]


def commutator(x,y):
    return x+y+inverse_word(x)+inverse_word(y)


def nested_word(letters):
    """Input generators labelled by nonnegative indices, words signed one-based."""
    w = [letters[0]+1]
    for a in letters[1:]:
        w = commutator(w,[a+1])
    return w


def push(letters, equation):
    """Expand to adjacent signed braid crossings, indices one-based.

    The longitude conjugates on the left. Products on the moving
    strand accumulate in reverse temporal order.
    """
    assert max(letters) < equation and len(set(letters)) == len(letters)
    out = []
    for g in reversed(nested_word(letters)):
        tail = list(range(equation,abs(g),-1))
        out += tail + [g,g] + inverse_word(tail)
    return out


def longitudes(word, meridians):
    N = len(meridians)
    original = list(range(N))
    L = [{} for _ in range(N)]
    M = meridians[:]
    for s in word:
        i = abs(s)-1
        j = i+1
        over, under = (i,j) if s > 0 else (j,i)
        v = M[over] if s > 0 else inv(M[over])
        u = original[under]
        L[u] = mul(v,L[u])
        M[under] = mul(mul(v,M[under]),inv(v))
        M[i], M[j] = M[j], M[i]
        original[i], original[j] = original[j], original[i]
    assert original == list(range(N))
    assert M == meridians
    return L


def central(L, n):
    assert all(set(v) <= {(0,n-1)} for v in L)
    return [v.get((0,n-1),0) for v in L]


# First five meridians are F0,F1,G,H,D. Four variable meridians follow.
# E_s are equation meridians, one per row.
U, E, N = 5, 9, 14


def braid(direction):
    word = []
    for s,(row,v0,v1) in enumerate(zip(TINY,TINY_V,direction,strict=True)):
        for k,i,j in row:
            block = push([U+i,U+j], E+s)
            word += (block if k>0 else inverse_word(block))*abs(k)
        for i,w in enumerate((v0,v1)):
            block = push([i,2,3,4],E+s)
            word += (inverse_word(block) if w>0 else block)*abs(w)
    return word


def controls(word, direction, t, x, y, rng):
    def random_small():
        return rng.randint(-5,5)
    def strip(A):
        return {ij:v for ij,v in A.items() if v}
    five = []
    three = []
    one = [{(0,1):-1}, {(0,1):-t}, {(1,2):-1}, {(2,3):-1}, {(3,4):-1}]
    for i in range(N):
        g = {(a,b):random_small() for a in range(5) for b in range(a+2,5)}
        if i<U:
            g.update(one[i])
        g[0,2],g[2,4] = x[i], y[i]
        five.append(strip(g))
        three.append(strip({(0,1):-x[i], (1,2):-y[i], (0,2):random_small()}))
    mu = central(longitudes(word,three),3)
    omega = central(longitudes(word,five),5)
    v = [c+t*d for c,d in zip(TINY_V,direction)]
    assert omega[:E] == mu[:E]
    assert not any(mu[:U])
    assert omega[E:] == [a-b for a,b in zip(mu[E:],v)]
    assert mu[E:] == [sum(k*(x[U+i]*y[U+j]-x[U+j]*y[U+i])
                         for k,i,j in row) for row in TINY]
    if not any(x[E:]+y[E:]):
        assert not any(omega[:E])
    return omega


def main():
    rng = Random(26012)
    for d in [[0]*5,[1,0,-1,2,0]]:
        word = braid(d)
        print('meridians',N,'crossings before reduction',len(word),'affine direction',d)
        for k in range(10):
            x,y = [[rng.randint(-4,4) for _ in range(N)] for _ in range(2)]
            t = rng.randint(-9,9)
            controls(word,d,t,x,y,rng)
            x[E:] = y[E:] = [0]*(N-E)
            controls(word,d,t,x,y,rng)
        print('20 paired evaluations, every longitude agrees with the cup and fourfold formulas')
    word = braid([0]*5)
    for z in (-2,-1,0,1,2,3):
        x,y = [0]*N,[0]*N
        x[U:E] = [1,0,z,0]
        y[U:E] = [0,1,0,z]
        v = controls(word,[0]*5,0,x,y,rng)
        assert v == [0]*(N-1)+[(2*z-1)*(3*z-1)]
        print('normalized z =', z,'all but the last longitude vanish, last =',v[-1])
    print('The check uses unreduced braid words. It does not build a hyperbolic triangulation.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    main()
