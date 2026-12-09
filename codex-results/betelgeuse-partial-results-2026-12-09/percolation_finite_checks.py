"""Check a 4-by-4 passage polynomial and one reported posterior inequality."""

from collections import Counter
from fractions import Fraction

VERTICES = tuple((x, y) for y in range(4) for x in range(4))
EDGES = tuple(
    tuple(
        j for j, (u, v) in enumerate(VERTICES)
        if abs(u - x) + abs(v - y) == 1
    )
    for x, y in VERTICES
)
START, END = 1, 4
expected = (0, 0, 0, 2, 25, 144, 506, 1211, 2086,
            2663, 2551, 1834, 969, 362, 91, 14, 1)

counts = Counter()
for mask in range(1 << len(VERTICES)):
    if not (mask & (1 << START) and mask & (1 << END)):
        continue
    reached = {START}
    pending = [START]
    while pending:
        for neighbor in EDGES[pending.pop()]:
            if neighbor not in reached and mask & (1 << neighbor):
                reached.add(neighbor)
                pending.append(neighbor)
    if END in reached:
        counts[mask.bit_count()] += 1

assert tuple(counts[k] for k in range(17)) == expected
q, v = map(Fraction, ("0.560235", "0.48470422"))
p = 1 - q
gap = p**2 - (q**3 + (q * v + p) * q**4) / (1 + q * v)
assert gap == Fraction(1700229185093645430686598523,
                       20344772299067200000000000000000000)
print("65,536 masks. Crossing polynomial coefficients:", expected)
print("Positive rational lower-check gap:", gap)
