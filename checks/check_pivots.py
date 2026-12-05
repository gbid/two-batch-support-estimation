"""Exact round-trip checks for the geometric EVAL proof's adaptive row elimination."""

from fractions import Fraction
from itertools import product
from random import Random


def run(x, weights, menus, phases, mock):
    pivots = []
    replies = []
    order = []
    side = 0
    for step, alternatives in enumerate(menus):
        raw = alternatives[side]
        row = list(map(Fraction, raw))
        predicted = Fraction(0)
        for pivot, oldrow, oldreply in pivots:
            coefficient = row[pivot] / oldrow[pivot]
            predicted += coefficient * oldreply
            row = [a - coefficient * b for a, b in zip(row, oldrow)]
        pivot = next((i for i in range(len(x)) if row[i] and x[i]), None)
        if pivot is None:
            remainder = 0
        else:
            assert pivot not in order
            order.append(pivot)
            remainder = row[pivot] * weights[pivot] if mock else sum(
                row[i] * x[i] * weights[i] for i in range(len(x))
            )
            pivots.append((pivot, row, remainder))
        reply = predicted + remainder
        if not mock:
            assert reply == sum(r * bit * z for r, bit, z in zip(raw, x, weights))
        replies.append(reply)
        # Exact branch depends on both numerator and denominator of the last reply.
        side = (reply.numerator + 3 * reply.denominator + phases[step]) % len(alternatives)
    return replies, pivots, order


def forward(x, w, menus, phases):
    answers, pivots, order = run(x, w, menus, phases, False)
    v = list(w)
    for i, row, z in pivots:
        v[i] = z / row[i]
    return v, answers, order


def inverse(x, v, menus, phases):
    answers, pivots, order = run(x, v, menus, phases, True)
    w = list(v)
    for i, row, _ in sorted(pivots, reverse=True):
        w[i] -= sum(row[j] * x[j] * w[j] / row[i] for j in range(i + 1, len(x)))
    return w, answers, order


def test():
    rng = Random(8152409)
    rounds = 0
    reverse_count = 0
    for n in (3, 4, 5):
        for x in product((0, 1), repeat=n):
            for _ in range(8):
                menus = [
                    [tuple(rng.choice((-1, 0, 1)) for _ in range(n)) for _ in range(3)]
                    for _ in range(2 * n)
                ]
                phases = [rng.randrange(7) for _ in menus]
                w = [Fraction(rng.randrange(10, 21), 10 * 97 ** (j + 1)) for j in range(n)]
                v, a, order = forward(x, w, menus, phases)
                repaired, b, order2 = inverse(x, v, menus, phases)
                assert a == b and order == order2 and repaired == w
                arbitrary_v = [Fraction(rng.randrange(-7, 8), rng.randrange(1, 11)) for _ in range(n)]
                w2, c, order3 = inverse(x, arbitrary_v, menus, phases)
                recovered, d, order4 = forward(x, w2, menus, phases)
                assert c == d and order3 == order4 and recovered == arbitrary_v
                reverse_count += any(i > j for i, j in zip(order, order[1:]))
                rounds += 1
    print(f"{rounds} adaptive rational cases with both global inverse identities and every exact reply verified")
    print(f"{reverse_count} cases included pivots discovered out of increasing order")


if __name__ == "__main__":
    test()
