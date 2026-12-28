"""Independent symbolic checks for the analytic steps outside the Lean files."""

import sympy as sp

x, m, k, t, b, u, z, w, v, a, c, l, s, M = sp.symbols(
    "x m k t b u z w v a c l s M", positive=True
)


def equal(lhs, rhs):
    err = sp.simplify(sp.expand(lhs - rhs))
    assert err == 0, err


phi = lambda y: (2 * y**3 - 3 * y**2 + 4 * y) / 3
P = lambda y: (y**4 + 2 * y**2 + 3 * y) / 6
equal(P(u + 1) - P(u), phi(u + 1))
equal(
    1 + b * (1 + b) * u**2 + b * phi(u) - phi(1 + b * u), 2 * b * (1 - b * b) * u**3 / 3
)
equal(48 * phi(u) - 23 * u**3, u * (3 * u - 8) ** 2)
equal(
    1 + b * (1 + b) * u**2 + 2 * (1 + b * u) ** 2 - (1 + b * u) - b * (2 * u * u - u),
    2 * (1 + b * u) ** 2 - b * (1 - b) * u**2,
)
equal(w**3 + 2 * v**3 - 3 * w * v * v, (w - v) ** 2 * (w + 2 * v))
equal(x**3 + w**3 - x * w * w - x * x * w, (x + w) * (x - w) ** 2)
B = lambda n: (n**4 + 2 * n**3 + 17 * n**2 + 112 * n + 60) / 192
beta = (k - 1) / (k + 2)
equal(
    B(k + 1) - B(k) - beta * (B(k) - B(k - 1)),
    1 + beta * (1 + beta) * ((k + 2) / 4) ** 2,
)
equal(u + 1 + b * (2 * M - 1 - b * u), 2 * M - (1 - b) * (2 * M - u - (1 + b * u)))
equal(
    (M - 1) * z * z + a * a - M * ((M - 1) * z / M + a / M) ** 2,
    (M - 1) / M * (z - a) ** 2,
)
equal(l * M / 2 + 2 * l * M * (M - 1), l * (4 * M**2 - 3 * M) / 2)
g = t - 1 + sp.exp(-t)
h = 2 * t - 5 + 4 * (1 + t) * sp.exp(-t) + sp.exp(-2 * t)
equal(g.diff(t, 2) + g.diff(t), 1)
equal(h.diff(t, 2) + h.diff(t), 2 * g.diff(t) ** 2)
for f in [g, h]:
    assert f.subs(t, 0) == f.diff(t).subs(t, 0) == 0
assert sp.limit(h / g**2, t, 0) == sp.Rational(2, 3)
print(
    "Viscosity identities, cubic certificate, descent coefficient and crossover verified"
)
