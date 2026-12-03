"""Verify all three published witnesses using only exact arithmetic."""

from collections import deque
from fractions import Fraction
import json
from math import factorial, isqrt
from pathlib import Path


def require(condition, description):
    if not condition:
        raise ValueError(description)


def distances(neighbors, start):
    depth = {start: 0}
    pending = deque([start])
    while pending:
        vertex = pending.popleft()
        for neighbor in neighbors[vertex]:
            if neighbor not in depth:
                depth[neighbor] = depth[vertex] + 1
                pending.append(neighbor)
    return depth


def load_graph(graph):
    n = graph["vertices"]
    edges = graph["edges"]
    require(n >= 2, "Expected at least two vertices")
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        require(0 <= u < v < n, f"Invalid edge {(u, v)}")
        require(v not in neighbors[u], f"Duplicate edge {(u, v)}")
        neighbors[u].add(v)
        neighbors[v].add(u)
    require(len(distances(neighbors, 0)) == n, "Graph is disconnected")
    adjacency = [[int(v in nbrs) for v in range(n)] for nbrs in neighbors]
    return adjacency, neighbors


def eigenvalues_above(adjacency, threshold):
    """Count positive pivots of A - threshold I by symmetric elimination."""
    require(threshold.denominator > 1, "Use a noninteger rational threshold")
    n = len(adjacency)
    matrix = [[Fraction(value) for value in row] for row in adjacency]
    for i in range(n):
        matrix[i][i] -= threshold
    positive = 0
    for i in range(n):
        pivot = matrix[i][i]
        # A noninteger rational is no root of a monic integer polynomial.
        # Hence all leading principal blocks of the shifted matrix are nonsingular.
        require(pivot != 0, "Unexpected zero pivot")
        positive += int(pivot > 0)
        for j in range(i + 1, n):
            if matrix[j][i] == 0:
                continue
            multiplier = matrix[j][i] / pivot
            for k in range(i + 1, n):
                matrix[j][k] -= multiplier * matrix[i][k]
    return positive


def rank(adjacency):
    rows = [[Fraction(value) for value in row] for row in adjacency]
    dimension = 0
    for column in range(len(rows)):
        index = next((i for i in range(dimension, len(rows)) if rows[i][column]), None)
        if index is None:
            continue
        rows[index], rows[dimension] = rows[dimension], rows[index]
        pivot = rows[dimension]
        for i in range(dimension + 1, len(rows)):
            if rows[i][column]:
                multiplier = rows[i][column] / pivot[column]
                rows[i] = [a - multiplier * b for a, b in zip(rows[i], pivot)]
        dimension += 1
    return dimension


def randic_lower_bound(edges, degrees):
    bound = Fraction(0)
    for u, v in edges:
        product = degrees[u] * degrees[v]
        root = isqrt(product)
        ceiling = root + int(root * root < product)
        bound += Fraction(1, ceiling)
    return bound


def main():
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    require(set(data) == {"121071", "722460", "1053551"}, "Unexpected witness IDs")

    adjacency, neighbors = load_graph(data["121071"])
    degrees = list(map(len, neighbors))
    trace = sum(degrees)
    randic_bound = randic_lower_bound(data["121071"]["edges"], degrees)
    threshold = Fraction(5999, 1000)
    require((len(adjacency), trace, randic_bound) == (60, 178, Fraction(208, 7)),
            "121071 graph parameters")
    require(threshold * randic_bound > trace and eigenvalues_above(adjacency, threshold) >= 2,
            "121071 strict inequality")
    print(f"121071: lambda2 > {threshold} and tr(L)/R <= {trace / randic_bound}")

    adjacency, neighbors = load_graph(data["722460"])
    dimension = rank(adjacency)
    max_degree = max(map(len, neighbors))
    threshold = Fraction(15, 2)
    require((len(adjacency), dimension, max_degree) == (32, 6, 9), "722460 graph parameters")
    require(Fraction(dimension + max_degree, 2) == threshold
            and eigenvalues_above(adjacency, threshold) >= 2, "722460 strict inequality")
    print(f"722460: lambda2 > {threshold} and (rank(A) + lambda1)/2 <= {threshold}")

    adjacency, neighbors = load_graph(data["1053551"])
    degrees = set(map(len, neighbors))
    diameter = max(max(distances(neighbors, v).values()) for v in range(len(adjacency)))
    require((len(adjacency), degrees, diameter) == (24, {12}, 2), "1053551 graph parameters")
    randic = Fraction(len(data["1053551"]["edges"]), 12)
    log_bound = Fraction(347, 500)
    require(sum(log_bound**k / factorial(k) for k in range(5)) > 2, "Upper bound on log 2")
    threshold = Fraction(9999, 1000)
    require(threshold**2 > randic**2 * log_bound
            and eigenvalues_above(adjacency, threshold) >= 2, "1053551 strict inequality")
    print(f"1053551: lambda2 > {threshold} and (R sqrt(log diam))^2 < {randic**2 * log_bound}")


if __name__ == "__main__":
    main()
