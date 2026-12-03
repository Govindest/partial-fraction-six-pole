"""Rational certificate for a six-pole partial-fraction collision in mo-178616."""

from dataclasses import dataclass
from fractions import Fraction as Q

from rational_interval import Interval, contraction_bounds


@dataclass(frozen=True)
class Jet:
    value: object
    gradient: tuple

    def __add__(self, other):
        return Jet(self.value + other.value,
                   tuple(a + b for a, b in zip(self.gradient, other.gradient)))

    def __neg__(self):
        return Jet(-self.value, tuple(-x for x in self.gradient))

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Jet(self.value * other.value,
                   tuple(a * other.value + self.value * b
                         for a, b in zip(self.gradient, other.gradient)))


def complex_mul(left, right):
    a, b = left
    c, d = right
    return (a * c - b * d, a * d + b * c)


def conjugate(z):
    return (z[0], -z[1])


def coefficients(reals, heights):
    poles = [z for a, b in zip(reals, heights) for z in ((a, b), (a, -b))]
    squares = [complex_mul(p, p) for p in poles]
    output = []
    for i in range(0, 6, 2):
        value = poles[i]
        for j, square in enumerate(squares):
            if j != i:
                value = complex_mul(value, (square[0] - squares[i][0],
                                            square[1] - squares[i][1]))
        output.append(value)
    return output


def evaluate(heights, scalar):
    n = len(heights)
    zero = scalar(0)

    def constant(x):
        return Jet(scalar(x), (zero,) * n)

    x = [Jet(h, tuple(scalar(i == j) for j in range(n)))
         for i, h in enumerate(heights)]
    reals = tuple(map(constant, (-1, Q(-17, 16), Q(-5, 4))))
    source = coefficients(reals, x[:3])
    target = coefficients(reals, [constant(Q(3, 2)) * x[0], *x[3:]])
    ratios = [complex_mul(t, conjugate(s)) for s, t in zip(source, target)]
    squares = [a * a + b * b for a, b in source]
    equations = [imag for _, imag in ratios]
    equations += [ratios[i][0] * squares[0] - ratios[0][0] * squares[i]
                  for i in (1, 2)]
    return [f.value for f in equations], [f.gradient for f in equations]


def main():
    center = tuple(map(Q, ("2.9941049733048", "1.2711307977864", "2.7827626941724",
                           "4.1755423650449", "1.3091124514345")))
    radius = Q(1, 10**9)
    box = [Interval(x - radius, x + radius) for x in center]
    assert all(x.lo > 0 for x in box)
    midpoint = evaluate(center, Q)
    _, jacobian = evaluate(box, Interval.point)
    step, derivative = contraction_bounds(midpoint, jacobian)
    # These bounds are strict comparisons between exact rational numbers.
    assert step < Q(3, 10**13)
    assert derivative < Q(1, 50000)
    assert step + derivative * radius < radius
    print("Box radius:", radius)
    print("Exact rational contraction and inward-map inequalities: PASS")
    print("Midpoint step (decimal display):", float(step))
    print("Jacobian norm upper bound (decimal display):", float(derivative))
    print("An admissible six-pole collision exists in this box.")


if __name__ == "__main__":
    main()
