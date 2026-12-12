"""Direct exact audit using prefix sums and a single autocorrelation per lag."""
import json
import sys
from fractions import Fraction
from itertools import accumulate
from pathlib import Path


def audit(path):
    data = json.loads(Path(path).read_text())
    n, d, heights = (data[key] for key in ("N", "D", "H"))
    if type(n) is not int or n < 1 or type(d) is not int or d < 1:
        raise ValueError("non-positive dimensions")
    if type(heights) is not list or len(heights) != n:
        raise ValueError("length mismatch")
    if not all(type(v) is int and 0 <= v <= d for v in heights):
        raise ValueError("invalid cell")
    prefix = list(accumulate(heights, initial=0))
    if 2 * prefix[-1] != n * d:
        raise ValueError("mass mismatch")
    values = {}
    for lag in range(n):
        dot = sum(a * b for a, b in zip(heights, heights[lag:]))
        values[lag] = d * (prefix[-1] - prefix[lag]) - dot
        values[-lag] = d * prefix[n - lag] - dot
    peak = max(values.values())
    return Fraction(2 * peak, n * d ** 2), values


if __name__ == "__main__":
    score, values = audit(sys.argv[1])
    peak = max(values.values())
    print("Signed shifts checked:", len(values))
    print("Peak:", peak)
    print("Maximizers:", sorted(k for k, t in values.items() if t == peak))
    print("Bound:", score)
