"""Independently certify the six-pole collision, using the scalar as a variable.

All assertions use rational arithmetic. The reported decimals are for readability.
No other MathLab code is imported.
"""

from fractions import Fraction as Q
from functools import reduce
from operator import mul


ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
WIDTH = 6
REAL_PARTS = tuple(map(Q, ("-1", "-1.0625", "-1.25")))
HEIGHT_CENTERS = tuple(map(Q, (
    "2.9941049733048", "1.2711307977864", "2.7827626941724",
    "4.1755423650449", "1.3091124514345",
)))
RADIUS = Q(1, 10**9)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def times(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def norm(x):
    return abs(x[0]) + abs(x[1])


def basis(index, coefficient):
    return tuple(coefficient if j == index else ZERO for j in range(WIDTH))


def affine_combine(left, right, combine):
    """Combine two affine forms represented by their centers and slope vectors."""
    center = combine(left[0], right[0])
    slopes = tuple(combine(x, y) for x, y in zip(left[1], right[1]))
    return center, slopes


def poles(center, alternate):
    shape = ((0, Q(3, 2)), (3, Q(1)), (4, Q(1))) if alternate else (
        (0, Q(1)), (1, Q(1)), (2, Q(1)),
    )
    for real, (index, scale) in zip(REAL_PARTS, shape):
        for signed_scale in (scale, -scale):
            yield (real, signed_scale * center[index]), basis(index, (Q(0), signed_scale))


def inverse_coefficient_factors(pole_list, index):
    factors = [pole_list[index]]
    for j, pole in enumerate(pole_list):
        if j != index:
            factors.append(affine_combine(pole, pole_list[index], minus))
            factors.append(affine_combine(pole, pole_list[index], plus))
    return factors


def value(factors):
    return reduce(times, (center for center, _ in factors), ONE)


def gradient(factors):
    slopes = [ZERO] * WIDTH
    for index, (_, factor_slopes) in enumerate(factors):
        product_of_others = value(factors[:index] + factors[index + 1:])
        slopes = [
            plus(current, times(product_of_others, slope))
            for current, slope in zip(slopes, factor_slopes)
        ]
    return slopes


def higher_degree_gradient_bound(factors, radius):
    """Weighted coefficient-sum bound on the gradient minus its center value."""
    coefficients = [Q(1)]
    for center, slopes in factors:
        constant = norm(center)
        linear = sum(map(norm, slopes))
        successor = [Q(0)] * (len(coefficients) + 1)
        for degree, coefficient in enumerate(coefficients):
            successor[degree] += constant * coefficient
            successor[degree + 1] += linear * coefficient
        coefficients = successor
    return sum(
        degree * coefficient * radius ** (degree - 1)
        for degree, coefficient in enumerate(coefficients) if degree >= 2
    )


def inverse(matrix):
    """Gauss–Jordan inversion over Q, returning the inverse on both sides."""
    work = [
        list(row) + [Q(i == j) for j in range(WIDTH)]
        for i, row in enumerate(matrix)
    ]
    for column in range(WIDTH):
        pivot_row = next(i for i in range(column, WIDTH) if work[i][column])
        work[column], work[pivot_row] = work[pivot_row], work[column]
        pivot = work[column][column]
        work[column] = [entry / pivot for entry in work[column]]
        for row in range(WIDTH):
            if row != column:
                multiple = work[row][column]
                work[row] = [a - multiple * b for a, b in zip(work[row], work[column])]
    return [row[WIDTH:] for row in work]


def multiply(left, right):
    return [[sum(a * b for a, b in zip(row, column)) for column in zip(*right)] for row in left]


def verify():
    original_poles = list(poles(HEIGHT_CENTERS, False))
    alternate_poles = list(poles(HEIGHT_CENTERS, True))
    first_original = value(inverse_coefficient_factors(original_poles, 0))
    first_alternate = value(inverse_coefficient_factors(alternate_poles, 0))
    # Use the real part of C_0(S)/C_0(T), rounded on the rational decimal lattice.
    ar, ai = first_original
    br, bi = first_alternate
    scalar = Q(round(((ar * br + ai * bi) / (br * br + bi * bi)) * 10**14), 10**14)
    assert scalar - RADIUS > 0
    assert all(height > RADIUS for height in HEIGHT_CENTERS)
    assert len(set(REAL_PARTS)) == 3 and all(real < 0 for real in REAL_PARTS)
    # d_1=3b_1/2 differs from b_1 throughout the box because b_1>0.

    values, jacobian, gradient_bounds = [], [], []
    multiplier = ((scalar, Q(0)), basis(5, ONE))
    for i in (0, 2, 4):
        s = inverse_coefficient_factors(original_poles, i)
        t = [multiplier] + inverse_coefficient_factors(alternate_poles, i)
        values.extend(minus(value(s), value(t)))
        derivative = [minus(a, b) for a, b in zip(gradient(s), gradient(t))]
        jacobian.extend([[entry[part] for entry in derivative] for part in (0, 1)])
        variation = higher_degree_gradient_bound(s, RADIUS) + higher_degree_gradient_bound(t, RADIUS)
        gradient_bounds.extend((variation, variation))

    inverse_jacobian = inverse(jacobian)
    identity = [[Q(i == j) for j in range(WIDTH)] for i in range(WIDTH)]
    assert multiply(inverse_jacobian, jacobian) == identity
    assert multiply(jacobian, inverse_jacobian) == identity
    displacement = max(abs(sum(a * b for a, b in zip(row, values))) for row in inverse_jacobian)
    lip_bound = max(
        sum(abs(entry) * bound for entry, bound in zip(row, gradient_bounds))
        for row in inverse_jacobian
    )
    assert lip_bound < 1
    assert displacement + lip_bound * RADIUS < RADIUS
    # Simple rational statement of the checked bounds for the accompanying proof.
    assert displacement < Q(3, 10**13)
    assert lip_bound < Q(1, 20000)
    print("Exact rational Gaussian elimination and all inequalities: PASS")
    print(f"Multiplier center: {scalar}")
    print(f"Multiplier interval: [{scalar - RADIUS}, {scalar + RADIUS}]")
    print(f"Displacement bound (decimal display): {float(displacement):.16g}")
    print(f"Contraction bound (decimal display): {float(lip_bound):.16g}")


if __name__ == "__main__":
    verify()
