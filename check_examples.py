"""Independent exact checks of the two examples in manuscript lines 1799-1809.
Python 3 standard library only. No original verification scripts are needed.
The Gram matrix H defines the geometry on a coordinate space. The listed
vectors V and w are multiplied by a common scale s, so actual pairings
are x^T H y / s^2. All calculations below use integers.
"""
from itertools import combinations
from collections import Counter


def require(condition, label):
    if not condition:
        raise ValueError(label)


def heptads():
    # Cyclic binary length-23 code. Verify the design directly below.
    poly = sum(1 << i for i in (11, 9, 7, 6, 5, 1, 0))
    blocks = []
    for a in range(1 << 12):
        c = 0
        for j in range(12):
            if a >> j & 1:
                c ^= poly << j
        if bin(c).count("1") == 7:
            blocks.append(frozenset(i for i in range(23) if c >> i & 1))
    require(len(blocks) == 253, "number of blocks")
    mult = Counter(A for B in blocks for A in combinations(sorted(B), 4))
    require(len(mult) == 8855 and set(mult.values()) == {1}, "4-design")
    require({len(A & B) for A, B in combinations(blocks, 2)} == {1, 3}, "intersections")
    return blocks


def data_28():
    # Seven coordinates. They reflect e_i - e_8 in the sum-zero subspace.
    # Norm comes from 2*(I+J). For a pair A the coordinates are
    # 1_A(i)-1/4 for 0≤i<7. The test vector has four positive signs.
    d, s = 7, 4
    H = [[2*(int(i == j)+1) for j in range(d)] for i in range(d)]
    V = [tuple(s*int(i in A)-1 for i in range(d)) for A in combinations(range(8), 2)]
    w = (1, 1, 1, 1, -1, -1, -1)
    return 3, s, H, V, w


def data_276():
    # H=4I+J is positive definite. The 23 basis vectors and the 253
    # block vectors (1/2)1_B - (1/6)1 give 276 representatives.
    # w = H^(-1) u, where u has five +1's and two -1's on a block.
    blocks = heptads()
    d, s = 23, 36
    H = [[4*int(i == j)+1 for j in range(d)] for i in range(d)]
    V = [tuple(s*int(i == j) for i in range(d)) for j in range(d)]
    V.extend(tuple(18*int(i in A)-6 for i in range(d)) for A in blocks)
    B = sorted(blocks[0])
    w = tuple(9*(int(i in B[:5])-int(i in B[5:]))-1 for i in range(d))
    return 5, s, H, V, w


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check(data):
    q, s, H, V, w = data
    d, n, b = len(H), len(V), q*q-1
    require(d == q*q-2 and 2*n == d*b, "dimension")
    Y = [[dot(row, v) for row in H] for v in V]
    y = [dot(row, w) for row in H]
    require(3*dot(w, y) == q*s*s, "dual norm")
    for i, v in enumerate(V):
        require(dot(v, Y[i]) == q*s*s, "norm")
        for j in range(i):
            require(abs(dot(v, Y[j])) == s*s, "angle")
    a = [dot(v, y) for v in V]
    require(set(abs(x) for x in a) == {0, s*s}, "integral dual pairings")
    for t in (2, 4):
        require(6*sum(x**t for x in a) == q*q*b*s**(2*t), "moment")
    S = [i for i in range(n) if a[i]]
    require(6*len(S) == q*q*b and 3*(n-len(S)) == (q*q-3)*b, "partition")
    for i in range(d):
        for j in range(d):
            f = sum(V[k][i]*Y[k][j] for k in range(n))
            g = sum(V[k][i]*Y[k][j] for k in S)
            h = b*w[i]*y[j]
            require(2*f == q*b*(i == j)*s*s, "full frame")
            require(6*(g-h) == b*q*(i == j)*s*s, "support operator")
            require(3*(f-g+h) == b*q*(i == j)*s*s, "complement operator")
    print(f"PASS q={q}, d={d}, n={n}, pairs={n*(n-1)//2}, partition={len(S)}+{n-len(S)}")


if __name__ == "__main__":
    check(data_28())
    check(data_276())
