"""Deterministic high precision checks. Run with Python, mpmath and SymPy."""

import mpmath as m
import sympy as sp
from pathlib import Path
import csv

m.mp.dps = 48
i, n = sp.symbols("i n", integer=True, positive=True)
weight = 1 + i / 2 - i * (i + 1) * (i + 2) / (2 * n * (n + 1))
S = (n**4 + 2 * n**3 + 17 * n**2 + 112 * n + 60) / 192
assert (
    sp.simplify(1 + sp.summation(weight * (2 * i * i - i + 15) / 16, (i, 1, n - 1)) - S)
    == 0
)


def trial(model, method, N, s):
    scale = model == "scale"
    sign = 1 if scale else -1

    def Q(x):
        return x[0] ** 2 + sign * x[1] ** 2

    def grad(x):
        a, b = x
        if scale:
            return m.matrix([-b * b, a * b]) / (a * a + b * b) ** m.mpf("1.5")
        assert b > 0
        return (a * b - 1) * m.matrix([b, a])

    def loss(x):
        a, b = x
        return 1 - a / m.norm(x) if scale else (a * b - 1) ** 2 / 2

    x = m.matrix([0, 1] if scale else [1, 0.5])
    x0 = x.copy()
    v = x * 0
    g0 = grad(x)
    K = Q(g0)
    G, H, rho = (2, 12, 0.5) if scale else (1.25, 3, 0.25)
    b = m.mpf(".9")
    drift = delta = c = C = B = R = poly = 0
    for j in range(N):
        beta = (m.mpf(j - 1) / (j + 2) if j else 0) if method == "schedule" else b
        y = x + beta * v if method != "HB" else x
        g = grad(y)
        if method != "HB":
            F = beta * (1 + beta) * Q(v) + s * s * Q(g)
            delta = beta * delta + F
            drift += delta
            R = beta * R + 1 + beta * (1 + beta) * c * c
            B += R
            c = 1 + beta * c
            C += c
            if method == "schedule":
                poly += (
                    1 + m.mpf(j) / 2 - m.mpf(j) * (j + 1) * (j + 2) / (2 * N * (N + 1))
                ) * F
        v = beta * v - s * g
        x = x + v
        if method == "HB":
            drift += (1 + b - 2 * b ** (N - j)) / (1 - b) * Q(v)
    obs = Q(x) - Q(x0)
    assert abs(obs - drift) < 1e-37, (obs, drift)
    if method == "schedule":
        assert abs(poly - obs) < 1e-37
        assert abs(B - int(S.subs(n, N) * 192) / m.mpf(192)) < 1e-29
    lo = hi = pred = None
    if method != "HB" and s * G * C <= rho:
        pred = s * s * B * K
        err = 2 * G * G * H * s * C * s * s * B
        lo, hi = pred - err, pred + err
        assert lo <= obs <= hi
    if scale and method == "HB":
        # Norm >= 1, speed <= 10s. Along the step norm >= 1-10s.
        assert 10 * s <= 0.5
        upper = (1 + b) / (1 - b) * (loss(x0) - loss(x)) / ((1 - b) / s - 6)
        assert abs(obs) <= upper
    else:
        upper = None
    return [
        model,
        method,
        N,
        *[
            float(z) if z is not None else ""
            for z in [s, obs, pred, lo, hi, upper, abs(obs - drift)]
        ],
    ]


rows = []
for model in ("scale", "relu"):
    for N in [25, 50, 100, 200, 400, 800]:
        for method in ("schedule", "fixed", "HB"):
            rows.append(trial(model, method, N, (m.mpf(".1") / N) ** 2))
    for N in [100, 200, 400, 800]:
        for method in ("schedule", "fixed", "HB"):
            rows.append(trial(model, method, N, (m.mpf("2") / N) ** 2))
for n0 in [1, 2, 3, 4, 5, 10, 17]:
    trial("scale", "schedule", n0, m.mpf("0.000001"))
with Path(__file__).with_name("drift.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(
        [
            "model",
            "method",
            "N",
            "s",
            "observed",
            "prediction",
            "lower",
            "upper",
            "HBupper",
            "error",
        ]
    )
    w.writerows(rows)
print("maximum residual", max(r[-1] for r in rows))
