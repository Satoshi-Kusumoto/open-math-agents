"""Recheck all three windows by trial division and Legendre factorial valuations."""
import json
from math import comb
from pathlib import Path


def factor(n):
    result = {}
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            result[divisor] = result.get(divisor, 0) + 1
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        result[n] = 1
    return result


def factorial_valuation(n, prime):
    total = 0
    while n:
        n //= prime
        total += n
    return total


def supply(n, prime):
    return factorial_valuation(2 * n, prime) - 2 * factorial_valuation(n, prime)


def window(n, k):
    demand = {}
    failures = {}
    for m in range(n - k, n + 1):
        for p, exponent in factor(m).items():
            demand[p] = demand.get(p, 0) + exponent
            available = supply(m, p)
            if exponent > available:
                failures.setdefault(m, {})[p] = (exponent, available)
    available = {p: supply(n, p) for p in demand}
    assert all(available[p] >= exponent for p, exponent in demand.items())
    return demand, available, failures


def check(n, k, filename, expected_failures):
    recorded = json.loads((Path(__file__).parent / 'evidence' / filename).read_text(encoding='utf8'))
    assert (recorded['n'], recorded['k']) == (n, k)
    demand, available, failures = window(n, k)
    for name, result in [('required', demand), ('available', available)]:
        assert {int(p): exponent for p, exponent in recorded[name].items()} == result
    assert [row['m'] for row in recorded['terms']] == list(range(n - k, n + 1))
    for row in recorded['terms']:
        m = row['m']
        assert {int(p): e for p, e in row['factorization'].items()} == factor(m)
        local = failures.get(m, {})
        if 'own_central_deficits' in row:
            assert {int(p): e for p, e in row['own_central_deficits'].items()} == {
                p: exponent - available for p, (exponent, available) in local.items()
            }
        else:
            assert {p: (e, a) for p, e, a in row['failing_prime_demand_supply']} == local
    assert failures == expected_failures
    print(f'k={k}, n={n}, {len(demand)} prime rows pass, failures={failures}')


if __name__ == '__main__':
    for t in range(1, 50):
        exact = factor(comb(2 * t, t))
        assert all(supply(t, p) == exact.get(p, 0) for p in (2, 3, 5, 7, 11, 13))
    check(15283895765, 5, 'independent-legendre.json',
          {15283895760: {3: (2, 0)}, 15283895763: {3: (1, 0)}})
    check(45512673283, 3, 'double-prime-independent-legendre.json',
          {45512673280: {2: (11, 10), 5: (1, 0)}})

    check(4009413504, 5, 'single-six-legendre.json',
          {4009413499: {7: (1, 0)}})
