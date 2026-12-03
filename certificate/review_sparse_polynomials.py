"""Independent exact replay; standard library only; no original certificate imports.

Expand paired quadratic factors into sparse rational polynomials. Differentiate
monomials, enclose the resulting polynomials entrywise, and use the cofactor
formula for the midpoint inverse. All tests/printed bounds use Fraction.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product

N = 5
ZERO = (0,) * N


def const(c):
    return {ZERO: Q(c)} if c else {}


def var(k):
    return {tuple(int(i == k) for i in range(N)): Q(1)}


def add(*polys):
    out = {}
    for p in polys:
        for e, c in p.items():
            out[e] = out.get(e, Q(0)) + c
    return {e: c for e, c in out.items() if c}


def scale(p, c):
    return {e: c * z for e, z in p.items()} if c else {}


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    out = {}
    for (e, c), (f, d) in product(p.items(), q.items()):
        ef = tuple(x + y for x, y in zip(e, f))
        out[ef] = out.get(ef, Q(0)) + c*d
    return {e: c for e, c in out.items() if c}


def sq(p):
    return mul(p, p)


def diff(p, k):
    return {e[:k] + (e[k]-1,) + e[k+1:]: c*e[k]
            for e, c in p.items() if e[k]}


def cmul(z, w):
    a, b = z
    c, d = w
    return sub(mul(a, c), mul(b, d)), add(mul(a, d), mul(b, c))


def Cs(a, b):
    u = [sub(const(ai*ai), sq(bi)) for ai, bi in zip(a, b)]
    v = [scale(bi, 2*ai) for ai, bi in zip(a, b)]
    out = []
    for i in range(3):
        # (a+ib)[(a-ib)^2-(a+ib)^2]
        c = (scale(sq(b[i]), 4*a[i]), scale(b[i], -4*a[i]*a[i]))
        for j in range(3):
            if i != j:
                d = sub(u[j], u[i])
                c = cmul(c, (add(sq(d), scale(sq(v[i]), -1), sq(v[j])),
                             scale(mul(d, v[i]), -2)))
        out.append(c)
    return out


def polynomial_system():
    a = [Q(-1), Q(-17, 16), Q(-5, 4)]
    x, y, z, u, v = (var(k) for k in range(N))
    s = Cs(a, [x, y, z])
    t = Cs(a, [scale(x, Q(3, 2)), u, v])
    dot = [add(mul(sr, tr), mul(si, ti)) for (sr, si), (tr, ti) in zip(s, t)]
    cross = [sub(mul(sr, ti), mul(si, tr)) for (sr, si), (tr, ti) in zip(s, t)]
    norms = [add(sq(sr), sq(si)) for sr, si in s]
    return cross + [sub(mul(dot[i], norms[0]), mul(dot[0], norms[i]))
                    for i in (1, 2)], s, t, dot, norms


def times(I, J):
    v = [x*y for x, y in product(I, J)]
    return min(v), max(v)


def scaled(c, I):
    return (c*I[0], c*I[1]) if c >= 0 else (c*I[1], c*I[0])


def evaluators(center, radius):
    assert all(x-radius > 0 for x in center)

    @lru_cache(None)
    def monomial(e):
        a = b = c = Q(1)
        for x, n in zip(center, e):
            a *= (x-radius)**n
            b *= x**n
            c *= (x+radius)**n
        return a, b, c

    def point(p):
        return sum((c*monomial(e)[1] for e, c in p.items()), Q(0))

    def interval(p):
        lo = hi = Q(0)
        for e, c in p.items():
            a, _, b = monomial(e)
            a, b = scaled(c, (a, b))
            lo += a
            hi += b
        return lo, hi

    return point, interval


def det(M):
    n = len(M)
    d = Q(0)
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        term = Q((-1)**inversions)
        for i in range(n):
            term *= M[i][p[i]]
        d += term
    return d


def inverse(M):
    n = len(M)
    d = det(M)
    assert d != 0
    return [[(-1)**(i+j) * det([[M[k][l] for l in range(n) if l != i]
                                 for k in range(n) if k != j])/d
             for j in range(n)] for i in range(n)]


def qsum(xs):
    return sum(xs, Q(0))


def main():
    center = tuple(Q(k, 10**13) for k in (29941049733048, 12711307977864,
                    27827626941724, 41755423650449, 13091124514345))
    radius = Q(1, 10**9)
    F, S, T, dot, norms = polynomial_system()
    point, interval = evaluators(center, radius)
    D = [[diff(f, j) for j in range(N)] for f in F]
    J0 = [[point(g) for g in row] for row in D]
    A = inverse(J0)
    for i, j in product(range(N), repeat=2):
        assert qsum(A[i][k]*J0[k][j] for k in range(N)) == int(i == j)
        assert qsum(J0[i][k]*A[k][j] for k in range(N)) == int(i == j)
    f0 = [point(f) for f in F]
    step = max(abs(qsum(a*f for a, f in zip(row, f0))) for row in A)
    J = [[interval(g) for g in row] for row in D]
    row_bounds = []
    for i in range(N):
        row_sum = Q(0)
        for j in range(N):
            bounds = [scaled(-A[i][k], J[k][j]) for k in range(N)]
            lo = int(i == j) + qsum(b[0] for b in bounds)
            hi = int(i == j) + qsum(b[1] for b in bounds)
            row_sum += max(abs(lo), abs(hi))
        row_bounds.append(row_sum)
    bound = max(row_bounds)
    assert bound < 1 and step + radius*bound < radius
    step_cap = Q(3, 10**13)
    assert step < step_cap
    # Give coarse exact rational upper bounds independent of decimal printing.
    den = 10**8
    caps = [int(r*den)+1 for r in row_bounds]
    for r, k in zip(row_bounds, caps):
        assert r < Q(k, den)
    bound_cap = Q(max(caps), den)
    assert step_cap + radius*bound_cap < radius
    print('step <', step_cap)
    print('row bounds <', [str(Q(k, den)) for k in caps])
    print('inward-map upper bound:', step_cap + radius*bound_cap, '<', radius)
    for label, C in [('S', S), ('T', T)]:
        signs = []
        for z in C:
            sign = []
            for p in z:
                lo, hi = interval(p)
                assert lo > 0 or hi < 0
                sign.append('+' if lo > 0 else '-')
            signs.append(''.join(sign))
        print(label, 'Re/Im signs on positive-height poles:', signs)
    d, n = interval(dot[0]), interval(norms[0])
    assert n[0] > 0 and d[0] > 0
    ratio = times(d, (1/n[1], 1/n[0]))
    k = 10**5
    lo, hi = Q(ratio[0]*k//1, k), Q(ratio[1]*k//1+1, k)
    assert 0 < lo < ratio[0] and ratio[1] < hi
    print('T/S multiplier enclosure:', lo, '< lambda <', hi)
    print('All exact rational assertions passed.')


if __name__ == '__main__':
    main()
