"""Exhaustive exact checks for the two-ticket COND-PR simulator (3 blocks)."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def direct(ticket, bits):
    block, flexible = divmod(ticket, 2)
    return 2 * block + (flexible and bits[block])


def query(order, bits, selected, known):
    prediction_hits = 0
    for ticket in order:
        block, flexible = divmod(ticket, 2)
        left = 2 * block
        if flexible and block not in known:
            if left not in selected and left + 1 not in selected:
                continue
            guess = int(left not in selected)
            prediction_hits += int(guess == bits[block])
            known.add(block)
        label = direct(ticket, bits)
        if label in selected:
            if block not in known:
                prediction_hits += int(bits[block] == 1)
                known.add(block)
            mass_tickets = 1 if bits[block] else 2
            return (label, mass_tickets), prediction_hits
    return None, prediction_hits


def check(blocks=3):
    tickets = range(2 * blocks)
    orders = list(permutations(tickets))
    all_inputs = list(product((0, 1), repeat=blocks))
    cases = 0
    for bits in all_inputs:
        for flags in product((False, True), repeat=2 * blocks):
            selected = {i for i in tickets if flags[i]}
            multiplicity = Counter(direct(t, bits) for t in tickets if direct(t, bits) in selected)
            expected = { (i, c): Fraction(c, multiplicity.total()) for i, c in multiplicity.items()} or {None: Fraction(1)}
            counts = Counter()
            for order in orders:
                output, hits = query(order, bits, selected, set())
                assert hits <= 1
                counts[output] += 1
            assert {x: Fraction(c, len(orders)) for x, c in counts.items()} == expected
            cases += 1
    # Every partial cache is examined in two blocks, enough for handling
    # previously exposed blocks in overlapping adaptive pools.
    checked_cached = 0
    for bits in product((0, 1), repeat=2):
        for flags in product((False, True), repeat=4):
            selected = {i for i in range(4) if flags[i]}
            for known_flags in product((False, True), repeat=2):
                known = {j for j in range(2) if known_flags[j]}
                for order in permutations(range(4)):
                    out, hits = query(order, bits, selected, known.copy())
                    out0, _ = query(order, bits, selected, set())
                    assert out == out0 and hits <= 1
                    checked_cached += 1
    print(f'{cases} input/query laws verified across {len(orders)} ticket permutations each')
    print(f'{checked_cached} cached executions verified')


if __name__ == '__main__':
    check()
