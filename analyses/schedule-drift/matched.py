"""Same local displacement budget on a normalized linear predictor."""

from pathlib import Path
import csv
import mpmath as m

m.mp.dps = 40
rows = []
for p in (0, 0.5, 1, 1.5):
    a = m.mpf(3)
    for exp in [5, 6, 7]:
        s = m.mpf(10) ** (-exp)
        k = 0
        x = m.matrix([0, 1])
        v = x * 0
        R = B = C = c = 0
        while True:
            b = 0 if k < 2 else m.mpf(k - 1) ** p / (m.mpf(k - 1) ** p + a)
            cn = 1 + b * c
            if s * (C + cn) > m.mpf(".001"):
                break
            R = b * R + 1 + b * (1 + b) * c * c
            B += R
            C += cn
            c = cn
            y = x + b * v
            g = m.matrix([-(y[1] ** 2), y[0] * y[1]]) / m.norm(y) ** 3
            v = b * v - s * g
            x += v
            k += 1
        drift = m.norm(x) ** 2 - 1
        assert abs(drift - s * s * B) <= 96 * s * C * s * s * B
        rows.append(
            [
                p,
                float(s),
                k,
                float(s * C),
                float(drift),
                float(drift / (s * C) ** 2),
                float(B / C**2),
            ]
        )
        print(p, exp, k, *[f"{v:.6g}" for v in rows[-1][3:]])
with Path(__file__).with_name("matched.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["p", "s", "N", "sC", "delta", "delta_over_sC2", "B_over_C2"])
    w.writerows(rows)
