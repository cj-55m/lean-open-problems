"""Exact finite checks of two root-deletion strictness witnesses."""

from itertools import combinations


def is_forest(vertices, edges, removed):
    parent = {vertex: vertex for vertex in vertices - removed}

    def find(vertex):
        while parent[vertex] != vertex:
            vertex = parent[vertex]
        return vertex

    for a, b in edges:
        if a in parent and b in parent:
            root_a, root_b = find(a), find(b)
            if root_a == root_b:
                return False
            parent[root_a] = root_b
    return True


def check(edges, intended, extra, vertex_count, edge_count, private_neighbors):
    vertices = set().union(*edges)
    assert len(vertices) == vertex_count and len(edges) == edge_count
    print(f"{vertex_count} vertices, {edge_count} edges")
    for size in range(len(intended) + 1):
        candidates = list(combinations(sorted(vertices), size))
        forests = [set(s) for s in candidates if is_forest(vertices, edges, set(s))]
        assert forests == ([intended] if size == len(intended) else [])
        print(f"size={size}: {len(candidates)} candidates, {len(forests)} feedback vertex set(s)")

    rows = [{b for a, b in edges if a == t} | {a for a, b in edges if b == t}
            for t in sorted(intended)]
    assert all(len(row) == private_neighbors + 1 for row in rows)
    assert all(a & b == {"v"} for a, b in combinations(rows, 2))
    ground = sorted(set().union(*rows, extra))
    for size in range(len(ground) + 1):
        for subset in combinations(ground, size):
            assert sum(len(row.difference(subset)) <= 1 for row in rows) <= size

    order = sorted(extra) + [vertex for row in rows for vertex in sorted(row - {"v"})]
    for row in rows:
        positions = [i for i, vertex in enumerate(order) if vertex in row]
        assert len(positions) == private_neighbors
        assert positions[-1] - positions[0] == private_neighbors - 1
    print(f"HP verified on {2 ** len(ground)} subsets and post-deletion intervals verified")


if __name__ == "__main__":
    intended = {f"t{i}" for i in range(1, 4)}
    original = [("v", "c")]
    smaller = [("v", "c")]
    for t in sorted(intended):
        original.append((t, "v"))
        for j in range(1, 3):
            a, b, d = (f"{t}-{j}-{suffix}" for suffix in ("a", "b", "d"))
            original.extend(((t, a), (a, b), (b, d), (d, t)))
        a, b, d, e = (f"{t}-{suffix}" for suffix in ("a", "b", "d", "e"))
        smaller.extend(((t, a), (a, b), (b, d), (d, t), (t, "v"), ("c", e), (e, t)))

    check(original, intended, {"c"}, 23, 28, 4)
    check(smaller, intended, set(), 17, 22, 3)
