"""Exact rational certificate search along the j=0 affine line for two moving pairs.

Integer s coordinates are enough to represent every rational s after a common
positive dilation, but the searched integer boxes are finite. Additional real
or conjugate blocks can remain fixed. Both initial imaginary weights zero is
reported separately. The modular gcd test is only a rejection filter.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, lcm

PRESIEVE = 65521


def mul(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def norm(a):
    return a[0]**2 + a[1]**2


def conjugate(a):
    return a[0], -a[1]


def scale(a, k):
    return a[0]*k, a[1]*k


def power(a, n):
    value = (1, 0)
    for _ in range(n):
        value = mul(value, a)
    return value


def invert_residue(poles, i):
    """Inverse residue in the author's X+s_j^2 variable; fixed sign is immaterial."""
    s = poles[i]
    s_squared = mul(s, s)
    for j, t in enumerate(poles):
        if i != j:
            s = mul(s, sub(mul(t, t), s_squared))
    return s


def check_candidate(poles, t):
    assert [s[0] for s in poles] == [s[0] for s in t]
    assert poles != t and all(s[0] > 0 for s in poles)
    ratio_test = []
    for i in range(len(poles)):
        a, b = invert_residue(poles, i), invert_residue(t, i)
        r, im = mul(a, conjugate(b))
        assert im == 0 and r != 0
        ratio_test.append(Fraction(r) / Fraction(norm(b)))
    assert len(set(ratio_test)) == 1
    # Reflect back to the source's negative-real-part convention. Conjugation
    # and a common sign preserve the common real proportionality.
    return {
        "s": [[str(-a), str(b)] for a, b in poles],
        "t": [[str(-a), str(b)] for a, b in t],
        "inverse_coefficient_scale": str(ratio_test[0]),
    }


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def mod_gcd_degree(a, b, p):
    """Return degree only if both nonzero leading coefficients survive mod p."""
    if not a or not b or a[-1] % p == 0 or b[-1] % p == 0:
        return None
    a, b = [x % p for x in a], [x % p for x in b]
    while b:
        v = pow(b[-1], -1, p)
        while len(a) >= len(b):
            q, d = a[-1] * v % p, len(a) - len(b)
            for i, c in enumerate(b):
                a[i+d] = (a[i+d] - q*c) % p
            trim(a)
        a, b = b, a
    return len(a) - 1


def rational_gcd(a, b):
    a, b = [Fraction(x) for x in a], [Fraction(x) for x in b]
    while b:
        while len(a) >= len(b):
            q, d = a[-1] / b[-1], len(a) - len(b)
            for i, c in enumerate(b):
                a[i+d] -= q*c
            trim(a)
        a, b = b, a
    return [x / a[-1] for x in a] if a else []


def primitive(p):
    if not p:
        return []
    denominator = lcm(*(x.denominator for x in p))
    p = [int(x*denominator) for x in p]
    g = gcd(*p)
    return [c//g for c in p]


def reduced_moment(z, w, c, e, u, v, degree):
    """Return the polynomial odd-moment change divided by its diagonal parameter."""
    return trim([
        comb(degree, j) * (
            mul(c, power(z, degree-j))[(-j) % 2] * (-1)**((j+1)//2) * u**j +
            mul(e, power(w, degree-j))[(-j) % 2] * (-1)**((j+1)//2) * v**j
        )
        for j in range(1, degree+1)
    ])


def reduced_real_moment(z, w, c, e, u, v, degree):
    """Use height squares as coordinates when both weights are real."""
    return trim([
        sum(
            (-1)**j * comb(degree, 2*j) * comb(j, k) * (
                c[0]*z[0]**(degree-2*j)*z[1]**(2*(j-k))*u**k +
                e[0]*w[0]**(degree-2*j)*w[1]**(2*(j-k))*v**k
            )
            for j in range(k, (degree+1)//2)
        )
        for k in range(1, (degree+1)//2)
    ])


def scan_real_weights(poles, z, w, c, e, count):
    d = gcd(c[0]*z[0], e[0]*w[0])
    u, v = e[0]*w[0]//d, -c[0]*z[0]//d
    g = []
    for degree in range(5, 2*len(poles)-2, 2):
        g = rational_gcd(g, reduced_real_moment(z,w,c,e,u,v,degree))
        if len(g) == 1:
            count["real-weight line has no nonzero common root"] += 1
            return
    while g and not g[0]:
        g.pop(0)
    if len(g) == 1:
        count["real-weight line only diagonal"] += 1
        return
    if len(g) != 2:
        count["real-weight line requires higher-degree analysis"] += 1
        print("real-weight nonlinear", poles, primitive(g))
        return
    t = -g[0]/g[1]
    b2, d2 = z[1]**2+t*u, w[1]**2+t*v
    if not (b2 > 0 and d2 > 0):
        count["real-weight line has no positive heights"] += 1
        return
    count["real-weight witness awaits exact verification"] += 1
    print("positive exact radicands", poles, str(b2), str(d2))


def exact_pair_scan(poles, count):
    z, w = poles[0], poles[2]
    if gcd(*(a for s in poles for a in s)) > 1:
        count["discarded dilation duplicate"] += 1
        return None
    count["primitive inputs"] += 1
    x, y = invert_residue(poles, 0), invert_residue(poles, 2)
    c, e = scale(conjugate(x), norm(y)), scale(conjugate(y), norm(x))
    d = gcd(c[1], e[1])
    if d == 0:
        count["both imaginary weights vanish"] += 1
        scan_real_weights(poles, z, w, c, e, count)
        return None
    u, v = e[1]//d, -c[1]//d
    # For p=4, the fixed magnitude ratio requires both heights
    # to move in the same direction.
    if len(poles) == 4 and u*v <= 0:
        count["opposite or zero changes excluded by p=4 modulus"] += 1
        return None
    first = reduced_moment(z,w,c,e,u,v,3)
    second = reduced_moment(z,w,c,e,u,v,5)
    if mod_gcd_degree(first, second, PRESIEVE) == 0:
        count["nonzero common root rejected mod prime"] += 1
        return None
    g = rational_gcd(first, second)
    if len(g) == 1:
        count["nonzero common root rejected over rationals"] += 1
        return None
    for degree in range(7, 2*len(poles)-2, 2):
        g = rational_gcd(g, reduced_moment(z,w,c,e,u,v,degree))
        if len(g) == 1:
            count["excluded by higher moments"] += 1
            return None
    while g and not g[0]:
        g.pop(0)
    if len(g) == 1:
        count["only diagonal roots"] += 1
        return None
    if len(g) != 2:
        count["uncertified nonlinear factors"] += 1
        print("nonlinear",poles,primitive(g))
        return None
    t = -g[0]/g[1]
    b, d = z[1]+t*u, w[1]+t*v
    if not (t and b > 0 and d > 0):
        count["nonadmissible line roots"] += 1
        return None
    return check_candidate(poles, [(z[0],b),(z[0],-b),(w[0],d),(w[0],-d),*poles[4:]])


def run_selftest():
    assert all(PRESIEVE % divisor for divisor in range(2, isqrt(PRESIEVE) + 1))
    # Difference of two complex monomial values minus its constant,
    # checked by independent exact substitution at sample integer arguments.
    z, w, c, e, u, v = (3, 2), (1, 4), (17, -3), (-2, 5), -4, 2
    for degree, parameter in product((3,5,7,9), (-5,-2,1,4)):
        p = reduced_moment(z,w,c,e,u,v,degree)
        exp = parameter * sum(k*parameter**j for j,k in enumerate(p))
        obs = (mul(c, power((z[0],z[1]+u*parameter),degree))[0] +
               mul(e, power((w[0],w[1]+v*parameter),degree))[0] -
               mul(c,power(z,degree))[0] - mul(e,power(w,degree))[0])
        assert exp == obs
    assert mod_gcd_degree([-1,0,1],[-1,1],PRESIEVE)==1
    assert mod_gcd_degree([0,1],[1,1],PRESIEVE)==0
    assert rational_gcd([-1,0,1],[-1,1])==[-1,1]


def run(height,mode):
    count = Counter()
    p_choices = {"p4": (4,), "real5": (5,), "real6": (6,)}
    for p in p_choices[mode]:
        for a in range(2,height+1):
            for c in range(1,a):
                extra = [r for r in range(1,height+1) if r not in (a,c)]
                if p == 4:
                    tails = [()]
                elif p == 5:
                    tails = [(r,) for r in extra]
                else:
                    tails = [(r,s) for i,r in enumerate(extra) for s in extra[i+1:]]
                for (b,d),tail in product(product(range(1,height+1),repeat=2),tails):
                    poles = [(a,b),(a,-b),(c,d),(c,-d),*((r,0) for r in tail)]
                    cert = exact_pair_scan(poles,count)
                    if cert:
                        print("CERTIFICATE",cert)
                        return
    print(mode, "height",height, dict(count), "no certificate")


if __name__ == '__main__':
    arg = argparse.ArgumentParser()
    arg.add_argument('height',type=int)
    arg.add_argument('mode',choices=['p4','real5','real6'])
    args = arg.parse_args()
    assert args.height > 0
    run_selftest()
    run(args.height,args.mode)
