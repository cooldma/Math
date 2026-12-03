"""Exact verification of the three counterexamples, Python 3.9+ stdlib only.

Reads explicit edge lists. No floating-point arithmetic, numerical eigensolvers,
downloaded code, or third-party packages are used.
"""
import csv
import json
import math
from collections import deque
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def adjacency(witness):
    n = witness['vertices']
    edges = [tuple(e) for e in witness['edges']]
    require(len(edges) == len(set(edges)), 'Duplicate edge')
    a = [[0] * n for _ in range(n)]
    for u, v in edges:
        require(0 <= u < v < n, 'Invalid edge or loop')
        a[u][v] = a[v][u] = 1
    return a


def metrics(a):
    ecc = []
    for root in range(len(a)):
        dist = [-1] * len(a)
        dist[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            for v, edge in enumerate(a[u]):
                if edge and dist[v] < 0:
                    dist[v] = dist[u] + 1
                    q.append(v)
        require(min(dist) >= 0, 'Disconnected graph')
        ecc.append(max(dist))
    return min(ecc), max(ecc)


def rational_rank(a):
    """Gaussian elimination over Q, independently of any rank tolerance."""
    b = [[Fraction(x) for x in row] for row in a]
    rank = 0
    for col in range(len(a)):
        pivot = next((j for j in range(rank, len(a)) if b[j][col]), None)
        if pivot is None:
            continue
        b[rank], b[pivot] = b[pivot], b[rank]
        for j in range(rank + 1, len(a)):
            if not b[j][col]:
                continue
            mult = b[j][col] / b[rank][col]
            b[j] = [x - mult * y for x, y in zip(b[j], b[rank])]
        rank += 1
    return rank


def multiply(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in bt] for row in a]


def characteristic_polynomial(a):
    """Newton identities from exact traces of A^j; descending coefficients."""
    n = len(a)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = [0]
    coeff = [1]
    for k in range(1, n + 1):
        power = multiply(power, a)
        traces.append(sum(power[i][i] for i in range(n)))
        numerator = -sum(coeff[k - j] * traces[j] for j in range(1, k + 1))
        require(numerator % k == 0, 'Nonintegral characteristic coefficient')
        coeff.append(numerator // k)
    return coeff


def polynomial_product(*factors):
    answer = [1]
    for factor in factors:
        out = [0] * (len(answer) + len(factor) - 1)
        for i, x in enumerate(answer):
            for j, y in enumerate(factor):
                out[i + j] += x * y
        answer = out
    return answer


def verify():
    expected = {
        '1128': '<= rank Adj * IndRand Adj + 1 2',
        '1053896': '<= large-2 eigen Adj * large eigen Adj log dia Adj',
        '1055221': '<= large-2 eigen Adj - ^ rank Adj rad Adj 1',
    }
    claims = {r['id']: r for r in csv.DictReader(
        (BASE / 'source_claims.csv').open(encoding='utf-8', newline=''))}
    for cid, prefix in expected.items():
        require(claims[cid]['statut'] == 'ouverte', 'Unexpected source status')
        require(claims[cid]['formule_prefixe'] == prefix, 'Source statement mismatch')
    witnesses = {w['conjecture_id']: w for w in json.loads(
        (BASE / 'witnesses.json').read_text(encoding='utf-8'))}
    require(set(witnesses) == set(expected), 'Unexpected witness IDs')
    results = []

    # #1128: K30 with one distinct leaf per clique vertex.
    w = witnesses['1128']
    a = adjacency(w)
    require(len(a) == 60 and sum(map(sum, a)) == 930, 'Wrong first graph size')
    for i in range(60):
        for j in range(60):
            edge = ((i < 30 and j < 30 and i != j) or
                    (i < 30 <= j and j == i + 30) or
                    (j < 30 <= i and i == j + 30))
            require(a[i][j] == int(edge), 'Wrong corona construction')
    require(metrics(a) == (2, 3), 'Wrong corona metrics')
    require(rational_rank(a) == 60, 'Wrong corona rank')
    require([sum(r) for r in a] == [30] * 30 + [1] * 30, 'Wrong degrees')
    # R=29/2+sqrt(30), and sqrt(30)<11/2 implies 3R<60.
    require(Fraction(11, 2) ** 2 > 30, 'Invalid square-root upper bound')
    require(3 * (Fraction(29, 2) + Fraction(11, 2)) == 60, 'Invalid RHS bound')
    results.append({'id': '1128', 'vertices': 60, 'edges': 465,
                    'rank': 60, 'R': '29/2+sqrt(30)', 'conclusion': '60 > 3R'})

    # #1053896: two K6's sharing vertex 0.
    w = witnesses['1053896']
    a = adjacency(w)
    require(len(a) == 11 and sum(map(sum, a)) == 60, 'Wrong second graph size')
    require(metrics(a) == (1, 2), 'Wrong second graph metrics')
    expected_poly = polynomial_product(*([[1, 1]] * 8), [1, -4], [1, -4, -10])
    require(characteristic_polynomial(a) == expected_poly, 'Wrong second spectrum')
    # The spectrum is {2+sqrt14,4,-1 (8 times),2-sqrt14} in descending order.
    require(3 ** 2 < 14 < 4 ** 2, 'Wrong root ordering')
    sqrt_upper = Fraction(1871, 500)
    log_upper = Fraction(347, 500)
    require(sqrt_upper ** 2 > 14, 'Invalid square-root certificate')
    exp_lower = sum((log_upper ** j / math.factorial(j) for j in range(7)), Fraction())
    # exp(x) > this finite Taylor sum > 2, hence log(2) < x.
    require(exp_lower > 2, 'Invalid logarithm certificate')
    rhs_upper = (2 + sqrt_upper) * log_upper
    require(rhs_upper == Fraction(996237, 250000) < 4, 'Invalid spectral inequality')
    results.append({'id': '1053896', 'vertices': 11, 'edges': 30,
                    'lambda2': 4, 'lambda1': '2+sqrt(14)', 'diameter': 2,
                    'rhs_strict_upper_bound': str(rhs_upper),
                    'conclusion': 'lambda2 > lambda1*log(diameter)'})

    # #1055221: a universal vertex over two disjoint complete bipartite K5,5's.
    w = witnesses['1055221']
    a = adjacency(w)
    require(len(a) == 21 and sum(map(sum, a)) == 140, 'Wrong third graph size')
    require(metrics(a) == (1, 2), 'Wrong third graph metrics')
    expected_poly = polynomial_product([1] + [0] * 16, [1, -5],
                                       [1, 5], [1, 5], [1, -5, -20])
    require(characteristic_polynomial(a) == expected_poly, 'Wrong third spectrum')
    require(rational_rank(a) == 5, 'Wrong third graph rank')
    # Roots: (5+sqrt105)/2 > 5 > 0 > (5-sqrt105)/2 > -5.
    require(10 ** 2 < 105 < 11 ** 2, 'Wrong third root ordering')
    require(5 > 5 ** 1 - 1, 'Third inequality does not fail')
    results.append({'id': '1055221', 'vertices': 21, 'edges': 70,
                    'lambda2': 5, 'rank': 5, 'radius': 1, 'rhs': 4,
                    'conclusion': '5 > 4'})
    return {'arithmetic': 'exact integers and rational numbers', 'passed': 3, 'results': results}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
