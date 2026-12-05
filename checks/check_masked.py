"""Exact finite check of the disclosed and direct OR-response distributions."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import log


def law(n, probability):
    return [
        probability ** x.bit_count() * (1 - probability) ** (n - x.bit_count())
        for x in range(2**n)
    ]


def transcript(rows, marked):
    return tuple(bool(row & marked) for row in rows)


def test():
    n = 3
    epsilon = Fraction(1, 32)
    count = 0
    worst_ratio = 0
    for p in (Fraction(1, 16), Fraction(1, 8), Fraction(1, 4)):
        marked_law = law(n, p / 2)
        for rows in combinations_with_replacement(range(2**n), 3):
            divergences = []
            for h in (p, (1 + 8 * epsilon) * p):
                direct = defaultdict(Fraction)
                enlarged = defaultdict(Fraction)
                for x, weight in enumerate(law(n, h)):
                    direct[transcript(rows, x)] += weight
                residual_law = law(n, (h - p / 2) / (1 - p / 2))
                for common, common_weight in enumerate(marked_law):
                    unknown = 0
                    for row in rows:
                        if not row & common:
                            unknown |= row
                    for y, residual_weight in enumerate(residual_law):
                        out = transcript(rows, common | (y & unknown))
                        assert out == transcript(rows, common | y)
                        enlarged[out] += common_weight * residual_weight
                assert direct == enlarged
                divergences.append(direct)
            low, high = divergences
            direct_kl = sum(float(w) * log(float(w / high[y])) for y, w in low.items())
            b = (p / 2) / (1 - p / 2)
            c = (p / 2 + 8 * epsilon * p) / (1 - p / 2)
            bit_kl = float(b) * log(float(b / c)) + float(1 - b) * log(float((1 - b) / (1 - c)))
            budget = bit_kl * sum(float(row.bit_count() * (1 - p / 2) ** row.bit_count()) for row in rows)
            assert direct_kl <= budget + 1e-14
            if budget:
                worst_ratio = max(worst_ratio, direct_kl / budget)
            count += 1
    print(f"{count} three-row cases, direct laws and masked laws exactly equal at both biases")
    print(f"Maximum observed direct KL / analytic upper budget {worst_ratio:.6f}")


if __name__ == "__main__":
    test()
