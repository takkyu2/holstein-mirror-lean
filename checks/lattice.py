#!/usr/bin/env python3
"""Independent finite lattice identities at the two parameter endpoints.

Keep the common real hopping and square roots symbolic when comparing
phases and signs. A channel of size 10^-16 disappears in 1+xi if rounded
to binary64 too early. All pivot and sign tests here use exact arithmetic.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import sys

EXAMPLES = [(3, 3, Q(31, 10)), (2, 4, Q(4)), (3, 32, Q(6)), (2, 32, Q(4))]
XI = Q(1, 10**16)
HOP = Q(1, 10**50)


def pivots(m):
    a = [[1+XI*(i == j) for j in range(m)] for i in range(m)]
    leading = []
    while a:
        p = a[0][0]
        assert p > 0
        leading.append(p)
        a = [[x-b[0]*y/p for x, y in zip(b[1:], a[0][1:])] for b in a[1:]]
    assert prod(leading) == (m+XI)*XI**(m-1)
    return min(leading)


def shift(x, j, l):
    y = list(x)
    y[j] = (y[j]+1) % l
    return tuple(y)


def colour(x):
    return (-1)**sum(x)


def translated_hole(x, k):
    return (-1)**sum(x[:k+1])


def sign(x, j):
    return (-1)**sum(x[:j])


def test(n, m, gamma, l):
    axes = range(n)
    count = Counter()
    for x in product(range(l), repeat=n):
        # An edge inside a cell connects two different orbital labels.
        for k in axes:
            assert -colour(x)*translated_hole(x, k)**2 == colour(shift(x, k, l))
        for i, j in combinations(axes, 2):
            assert (sign(x, i)*sign(shift(x, i, l), j)
                    *sign(shift(x, j, l), i)*sign(x, j)) == -1
            count['flux'] += 1
        for j in axes:
            y = shift(x, j, l)
            for k in axes:
                assert (-sign(x, j)*translated_hole(x, k)
                        *translated_hole(y, k) == sign(shift(x, k, l), j))
                # Exponent measured in units of half the applied pair angle.
                # Conjugate the seam by site phases exp(i s x_k/2).
                seam = l*int(k == j and y[k] == 0)
                assert seam + y[k] - x[k] == int(j == k)
                count['translation/gauge'] += 1
            if x[j] == 0:
                v, flux, twist = x, 1, 0
                for _ in range(l):
                    flux *= sign(v, j)
                    v = shift(v, j, l)
                    twist += l*int(v[j] == 0)
                assert v == x and flux == 1 and twist == l
                count['cycle'] += 1
    # Check all neighbors independently of the formula for the maximal row.
    # The other cells never coincide with the point itself.
    origin = (0,)*n
    weights = Counter()
    for y in product(range(l), repeat=n):
        delta = sum(min(v, l-v) for v in y)
        for b in range(m):
            if y == origin and b:
                weights['inside'] += 1
            elif delta == 1:
                weights['outside'] += 1+XI*(b == 0)
    assert weights['inside'] == m-1 and weights['outside'] == 2*n*(m+XI)
    assert gamma <= 2*n and m <= 32
    with localcontext() as ctx:
        ctx.prec = 60

        def decimal(x):
            return Decimal(x.numerator)/Decimal(x.denominator)

        row = (weights['inside']*(decimal(gamma)/m).sqrt()
               + decimal(weights['outside'])/Decimal(m).sqrt())
        assert row < 1024 and decimal(HOP)*row*16 < Decimal('0.01')
        print(f'n={n} m={m} gamma={gamma} L={l} row/t={row:.23f} '
              f'smallest pivot={decimal(pivots(m)):.8E} {dict(count)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    print('seed none, Python', sys.version.split()[0],
          'xi=1e-16 t=1e-50, pivots for channel before t/sqrt(m)')
    for example, length in product(EXAMPLES, (6, 10, 14)):
        test(*example, length)
    print('PASS')
