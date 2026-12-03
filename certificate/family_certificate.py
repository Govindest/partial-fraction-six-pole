"""Exact enclosure for a three-parameter family of six-pole collisions."""

from fractions import Fraction as Q
from mo178616_certificate import Jet, coefficients, complex_mul, conjugate, evaluate
from rational_interval import Interval, inverse


HEIGHT_CENTER = tuple(map(Q, ("2.9941049733048", "1.2711307977864",
                              "2.7827626941724", "4.1755423650449",
                              "1.3091124514345")))
PARAMETER_CENTER = (Q(-17, 16), Q(-5, 4), Q(3, 2))
HEIGHT_RADIUS = Q(1, 10**9)
PARAMETER_RADIUS = Q(1, 10**12)


def parameterized_evaluate(heights, parameters, scalar):
    dimension = len(heights) + len(parameters)
    zero_gradient = (scalar(0),) * dimension
    variables = [Jet(h, tuple(scalar(i == j) for j in range(dimension)))
                 for i, h in enumerate((*heights, *parameters))]
    heights, (a2, a3, ratio) = variables[:5], variables[5:]
    reals = (Jet(scalar(-1), zero_gradient), a2, a3)
    source = coefficients(reals, heights[:3])
    target = coefficients(reals, [ratio * heights[0], *heights[3:]])
    ratios = [complex_mul(t, conjugate(s)) for s, t in zip(source, target)]
    norms = [a * a + b * b for a, b in source]
    equations = [imag for _, imag in ratios]
    equations.extend(ratios[i][0] * norms[0] - ratios[0][0] * norms[i]
                     for i in (1, 2))
    return [f.value for f in equations], [f.gradient for f in equations]


def box(center, radius):
    return [Interval(c - radius, c + radius) for c in center]


def interval_dot(row, column):
    value = Interval.point(0)
    for coefficient, entry in zip(row, column):
        value += Interval.point(coefficient) * entry
    return value


def main():
    x_box = box(HEIGHT_CENTER, HEIGHT_RADIUS)
    parameter_box = box(PARAMETER_CENTER, PARAMETER_RADIUS)
    assert all(h.lo > 0 for h in x_box)
    a2, a3, ratio = parameter_box
    assert a3.hi < a2.lo and a2.hi < -1 and ratio.lo > 1
    assert x_box[1].hi < x_box[3].lo and x_box[2].lo > x_box[4].hi

    values, gradients = parameterized_evaluate(HEIGHT_CENTER, PARAMETER_CENTER, Q)
    height_jacobian = [row[:5] for row in gradients]
    assert (values, height_jacobian) == evaluate(HEIGHT_CENTER, Q)
    a = inverse(height_jacobian)
    _, parameter_gradients = parameterized_evaluate(
        tuple(map(Interval.point, HEIGHT_CENTER)), parameter_box, Interval.point
    )
    _, jacobian = parameterized_evaluate(x_box, parameter_box, Interval.point)
    parameter_columns = tuple(zip(*(row[5:] for row in parameter_gradients)))
    step = max(
        abs(sum(coefficient * value for coefficient, value in zip(row, values)))
        + PARAMETER_RADIUS * sum(interval_dot(row, column).magnitude()
                                 for column in parameter_columns)
        for row in a
    )
    columns = tuple(zip(*(row[:5] for row in jacobian)))
    derivative_bound = max(
        sum((Interval.point(i == j) - interval_dot(row, column)).magnitude()
            for j, column in enumerate(columns))
        for i, row in enumerate(a)
    )
    assert step < Q(1, 10**10)
    assert derivative_bound < Q(1, 10000)
    assert step + derivative_bound * HEIGHT_RADIUS < HEIGHT_RADIUS
    print("Uniform exact inequalities: step < 1/10000000000, derivative < 1/10000")
    print(f"Parameter radius: {PARAMETER_RADIUS}. Height radius: {HEIGHT_RADIUS}.")
    print(f"Decimal displays: step <= {float(step)}, derivative <= {float(derivative_bound)}")


if __name__ == "__main__":
    main()
