"""Exact rational interval arithmetic and a box contraction certificate."""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    @classmethod
    def point(cls, value):
        return cls(Q(value), Q(value))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        endpoints = (self.lo * other.lo, self.lo * other.hi,
                     self.hi * other.lo, self.hi * other.hi)
        return Interval(min(endpoints), max(endpoints))

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))


def inverse(matrix):
    """Invert a square matrix by exact rational elimination."""
    n = len(matrix)
    rows = [list(row) + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise ValueError("Singular midpoint Jacobian")
        rows[pivot], rows[j] = rows[j], rows[pivot]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def contraction_bounds(center_evaluation, box_jacobian):
    """Return exact bounds on the Newton map's midpoint step and derivative norm.

    center_evaluation is (F(x0), J(x0)) over rationals. box_jacobian encloses
    every derivative on a closed box. For a common radius r, a zero exists
    uniquely in the box if derivative < 1 and step + r * derivative < r.
    """
    values, jacobian = center_evaluation
    a = inverse(jacobian)
    n = len(values)
    step = max(abs(sum(a[i][k] * values[k] for k in range(n))) for i in range(n))
    row_bounds = []
    for i in range(n):
        row = Q(0)
        for j in range(n):
            bound = Interval.point(int(i == j))
            for k in range(n):
                bound -= Interval.point(a[i][k]) * box_jacobian[k][j]
            row += bound.magnitude()
        row_bounds.append(row)
    return step, max(row_bounds)
