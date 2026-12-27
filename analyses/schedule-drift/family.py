"""Schedule-only sequence and asymptotic checks for the schedule factors theorem."""

from pathlib import Path
import csv, math

with Path(__file__).with_name("family.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["p", "N", "C", "B", "log2ratio", "normalized"])
    for p in [0, 0.25, 0.5, 0.75, 1, 1.25, 2]:
        C = c = B = R = 0.0
        last = None
        for k in range(2**18):
            beta = 0 if k < 2 else (k - 1) ** p / ((k - 1) ** p + 3)
            R = beta * R + 1 + beta * (1 + beta) * c * c
            B += R
            c = beta * c + 1
            C += c
            n = k + 1
            if n >= 128 and n & (n - 1) == 0:
                e = math.log2(B / last) if last else None
                if p == 1:
                    assert (
                        abs(192 * B / (n**4 + 2 * n**3 + 17 * n**2 + 112 * n + 60) - 1)
                        < 1e-10
                    )
                w.writerow([p, n, C, B, e, B / n ** (1 + 3 * min(p, 1))])
                last = B
                if n == 2**18:
                    print(p, round(e, 5), B / n ** (1 + 3 * min(p, 1)))
