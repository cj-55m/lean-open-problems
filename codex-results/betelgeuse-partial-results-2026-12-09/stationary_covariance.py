#!/usr/bin/env python3
"""Exact stationary covariance of the open harmonic chain (standard library only)."""

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement


def solve(rows, rhs):
    """Sparse Gaussian elimination over the rationals, with row pivoting."""
    size = len(rows)
    for col in range(size):
        pivot = next((i for i in range(col, size) if rows[i].get(col)), None)
        if pivot is None:
            raise ArithmeticError(f"singular covariance operator at column {col}")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rhs[col], rhs[pivot] = rhs[pivot], rhs[col]
        for row in range(col + 1, size):
            entry = rows[row].pop(col, 0)
            if not entry:
                continue
            factor = entry / Fraction(rows[col][col])
            for j, coefficient in rows[col].items():
                if j > col:
                    updated = rows[row].get(j, 0) - factor * coefficient
                    if updated:
                        rows[row][j] = updated
                    else:
                        rows[row].pop(j, None)
            rhs[row] -= factor * rhs[col]

    solution = [Fraction(0)] * size
    for row in reversed(range(size)):
        tail = sum(value * solution[col] for col, value in rows[row].items() if col > row)
        solution[row] = (rhs[row] - tail) / rows[row][row]
    return solution


def stationary_covariance(atoms, friction, exchange, left, right):
    """Coordinates are r_1,...,r_(atoms-1),p_0,...,p_(atoms-1)."""
    if atoms < 2 or friction <= 0 or exchange < 0 or min(left, right) < 0:
        raise ValueError("need at least two atoms, positive friction and nonnegative exchange and temperatures")
    friction, exchange, left, right = map(Fraction, (friction, exchange, left, right))
    bonds = atoms - 1
    dim = bonds + atoms
    pairs = list(combinations_with_replacement(range(dim), 2))
    index = {pair: i for i, pair in enumerate(pairs)}
    drift = [{} for _ in range(dim)]
    swaps = []
    for stretch in range(bonds):
        p, q = bonds + stretch, bonds + stretch + 1
        drift[stretch].update({p: -1, q: 1})
        drift[p][stretch], drift[q][stretch] = 1, -1
        permutation = list(range(dim))
        permutation[p], permutation[q] = q, p
        swaps.append(permutation)
    drift[bonds][bonds] = drift[-1][dim - 1] = -friction
    bath = {bonds: 2 * friction * left, dim - 1: 2 * friction * right}

    rows, rhs = [], []
    for i, j in pairs:
        row = {}
        for k, value in drift[i].items():
            col = index[min(k, j), max(k, j)]
            row[col] = row.get(col, 0) + value
        for k, value in drift[j].items():
            col = index[min(i, k), max(i, k)]
            row[col] = row.get(col, 0) + value
        diagonal = index[i, j]
        for permutation in swaps:
            p, q = sorted((permutation[i], permutation[j]))
            if (p, q) != (i, j):
                col = index[p, q]
                row[col] = row.get(col, 0) + exchange
                row[diagonal] = row.get(diagonal, 0) - exchange
        rows.append({col: value for col, value in row.items() if value})
        rhs.append(-bath.get(i, Fraction(0)) if i == j else Fraction(0))

    values = solve([row.copy() for row in rows], rhs.copy())
    if any(sum(value * values[col] for col, value in row.items()) != target
           for row, target in zip(rows, rhs)):
        raise ArithmeticError("stationary covariance residual is nonzero")
    covariance = [[Fraction(0)] * dim for _ in range(dim)]
    for (i, j), value in zip(pairs, values):
        covariance[i][j] = covariance[j][i] = value
    return covariance


def current(covariance, friction, exchange, left, right):
    """Verify the bath and every bond current agree with left-to-right sign."""
    friction, exchange, left, right = map(Fraction, (friction, exchange, left, right))
    bonds = len(covariance) // 2
    left_current = friction * (left - covariance[bonds][bonds])
    right_current = friction * (covariance[-1][-1] - right)
    if left_current != right_current:
        raise ArithmeticError("bath currents disagree")
    for stretch in range(bonds):
        p, q = bonds + stretch, bonds + stretch + 1
        harmonic = -(covariance[stretch][p] + covariance[stretch][q]) / 2
        exchange_current = exchange * (covariance[p][p] - covariance[q][q]) / 2
        if harmonic + exchange_current != left_current:
            raise ArithmeticError(f"bond {stretch + 1} current disagrees with bath current")
    return left_current


def check_two_atoms(friction, exchange, left, right):
    covariance = stationary_covariance(2, friction, exchange, left, right)
    total = left + right
    v = friction**2 * (right - left) / (1 + friction**2 + friction * exchange)
    transform = ((1, 0, 0), (0, 1, 1), (0, -1, 1))
    transformed = [[sum(u[i] * covariance[i][j] * w[j] for i in range(3) for j in range(3))
                    for w in transform] for u in transform]
    assert transformed == [[total / 2, v / friction, 0],
                           [v / friction, total, v], [0, v, total]]
    expected = friction * (left - right) * (1 + friction * exchange) / (
        2 * (1 + friction**2 + friction * exchange))
    assert current(covariance, friction, exchange, left, right) == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--friction", type=Fraction, default=Fraction(1))
    parser.add_argument("--exchange", type=Fraction, default=Fraction(1))
    parser.add_argument("--left", type=Fraction, default=Fraction(2))
    parser.add_argument("--right", type=Fraction, default=Fraction(1))
    parser.add_argument("--max-atoms", type=int, default=7)
    args = parser.parse_args()
    friction, exchange, left, right = args.friction, args.exchange, args.left, args.right
    check_two_atoms(friction, exchange, left, right)
    check_two_atoms(Fraction(2, 3), Fraction(3, 5), Fraction(7, 4), Fraction(11, 6))
    for atoms in range(2, args.max_atoms + 1):
        covariance = stationary_covariance(atoms, friction, exchange, left, right)
        flux = current(covariance, friction, exchange, left, right)
        print(f"{atoms}\t{flux}\t{float(flux):.12g}")


if __name__ == "__main__":
    main()
