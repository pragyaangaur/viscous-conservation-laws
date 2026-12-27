"""Fixed-within-run damping and restart checks on the normalized predictor."""

import csv
from pathlib import Path
import mpmath as mp
import sympy as sy

mp.mp.dps = 45
z = sy.symbols("z", positive=True)
g = z - 1 + sy.exp(-z)
b = 2 * z - 5 + 4 * (1 + z) * sy.exp(-z) + sy.exp(-2 * z)
assert sy.simplify(b.diff(z, 2) + b.diff(z) - 2 * g.diff(z) ** 2) == 0
assert b.subs(z, 0) == b.diff(z).subs(z, 0) == 0
assert sy.limit(b / g**2, z, 0) == sy.Rational(2, 3)
d = mp.mpf("0.001")


def P(n):
    return (n**4 + 2 * n * n + 3 * n) / 6


def trial(kind, param, exp):
    s = mp.mpf(10) ** (-exp)
    h = mp.sqrt(s)
    if kind == "damping":
        x = mp.mpf(param)
        G = x - 1 + mp.exp(-x)
        nu = mp.sqrt(G / d)
        limit = (
            (2 * x - 5 + 4 * (1 + x) * mp.exp(-x) + mp.exp(-2 * x)) / G**2
            if param
            else mp.mpf(2) / 3
        )
    else:
        period = int(mp.nint(mp.mpf(param) / h))
        # Periods here divide the limiting displacement budget exactly.
        limit = mp.mpf(param) ** 2 / (3 * d)
    a, vx, vy = mp.mpf(0), mp.mpf(0), mp.mpf(0)
    y = mp.mpf(1)
    c = C = R = B = M = S = mp.mpf(0)
    k = 0
    while True:
        beta = (
            0 if not k else (1 - nu * h if kind == "damping" else int(k % period != 0))
        )
        assert 0 <= beta <= 1
        cn = 1 + beta * c
        if C + cn > d / s:
            break
        R = beta * R + 1 + beta * (1 + beta) * c * c
        B += R
        c = cn
        C += c
        M = max(M, c)
        S += c**3
        u = a + beta * vx
        w = y + beta * vy
        ng = (u * u + w * w) ** mp.mpf("1.5")
        vx = beta * vx + s * w * w / ng
        vy = beta * vy - s * u * w / ng
        a += vx
        y += vy
        k += 1
    D = a * a + y * y - 1
    assert abs(D - s * s * B) <= 96 * s * C * s * s * B
    assert P(M) <= B + mp.mpf("1e-20") and B <= (1 + 2 * M**2) * C
    assert 23 * S <= 48 * B and B <= 6 * S
    if kind == "restart":
        q, r = divmod(k, period)
        assert B == q * P(mp.mpf(period)) + P(mp.mpf(r))
    return [
        kind,
        param,
        float(s),
        k,
        *map(float, [s * C, h * M, B / C**2, D / (s * C) ** 2, limit]),
    ]


with Path(__file__).with_name("crossover.csv").open("w") as out:
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(
        [
            "family",
            "z_or_period_times_sqrt_s",
            "s",
            "N",
            "sC",
            "peak_times_sqrt_s",
            "B_over_C2",
            "drift_over_sC_squared",
            "limit_factor",
        ]
    )
    for kind, grid in [("damping", [0, 1, 4]), ("restart", [".01", ".02"])]:
        for value in grid:
            for exp in (6, 8, 10):
                writer.writerow(trial(kind, value, exp))
