from ctypes import CDLL, POINTER, c_int, c_uint64
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from random import Random
from subprocess import run

with TemporaryDirectory(prefix="matching-checker-") as temp:
    source = Path(__file__).with_name("partition_checker.c")
    library = Path(temp) / "partition_checker.so"
    run(["cc", "-O3", "-std=c11", "-shared", "-fPIC", str(source), "-o", str(library)], check=True)
    dll = CDLL(str(library))
    dll.check.argtypes = [c_int]*4 + [POINTER(c_int)] + [POINTER(c_uint64)]*3
    dll.check.restype = c_int


seeds = ((1,2,3,24), (6,7,8,9), (2,11,12,13), (2,3,16,17), (2,3,4,21))
extra = ((1,21,22,24), (2,3,4,23), (5,6,7,8), (9,10,11,12),
         (13,14,15,16), (17,18,19,20))

def board(n, b, draws, anchors=(), extra=()):
    edges = list(combinations(range(1, n+1), 4))
    idx = {edge: i for i, edge in enumerate(edges)}
    upper = [1 << i for i in range(len(edges))]
    for i in reversed(range(len(edges))):
        edge = edges[i]
        for j, x in enumerate(edge):
            if x+1 < (edge[j+1] if j < 3 else n+1):
                successor = edge[:j] + (x+1,) + edge[j+1:]
                upper[i] |= upper[idx[successor]]
    pool = ((1 << len(edges))-1) ^ upper[idx[tuple(b*j for j in range(1, 5))]]
    width = (len(edges)+63)//64
    rng = Random(184)
    universe = set(range(1, 4*b+1))
    rows = set()

    def add(partition):
        partition = tuple(partition)
        assert len(partition) == b and set(sum(partition, ())) == universe
        row = tuple(sorted(idx[e] for e in partition))
        if all(pool >> i & 1 for i in row):
            rows.add(row)

    for anchor, count in [((), draws)] + [(e, 3500) for e in anchors]:
        order = sorted(universe.difference(anchor))
        for _ in range(count):
            rng.shuffle(order)
            partition = [tuple(sorted(order[j:j+4]))
                         for j in range(0, len(order), 4)]
            add(partition + ([anchor] if anchor else []))
    if extra:
        add(extra)
    flat = (c_int*(b*len(rows)))(*(x for row in sorted(rows) for x in row))
    raw = (c_uint64*(width*len(edges))).from_buffer_copy(
        b"".join(x.to_bytes(8*width, "little") for x in upper))

    def check(quota, required=()):
        def words(x):
            return (c_uint64*width).from_buffer_copy(x.to_bytes(8*width, "little"))
        result = dll.check(width, b, len(rows), quota, flat, raw, words(pool),
                           words(sum(1 << idx[e] for e in required)))
        print(n, b, quota, len(rows), result, flush=True)
        assert result > 0
    return check

board(24, 5, 15000)(5782)
board(25, 6, 25000, seeds)(7945, seeds + ((1,2,23,24),))
board(25, 6, 25000, seeds, extra)(7945, seeds + ((2,3,4,23),))

N = 1540
points, minimum = 0, float("inf")
for b in range(282, 771):
    q, a = divmod(min(6*b, 2448), 816)
    c = (816-a)*q*(6-q) + a*(q+1)*(5-q)
    for t in range(min(910, N-2*b)+1):
        u = N-t
        L = 952*(N*u-(u-2*b)**2) - min(969*N*t, 1122*t*u)
        violation = 15*L - 2*N*(910-t)*c
        assert violation > 0
        minimum = min(minimum, violation)
        points += 1
assert (points, minimum) == (237999, 1798816320)
