"""Exact checks for characteristic-two finite-group crossing obstructions.

Python standard library only. Run:
    python3 crossing-obstruction-checks-revised.py
    python3 crossing-obstruction-checks-revised.py --exhaustive

The default checks construct literal full four-tensor flattenings for the
named witnesses and compare all sixteen one-bit invariant tables with their
convolution blocks. It also checks the literal full cuts and F_4 Wigner
normalization for all 512 binary 3-by-3 matrices on cyclic labels mod 3.
Seeded even-cyclic tests use both F_2 and F_4 coefficients, arbitrary
common-period kernels, kernels with prescribed periods in both banks,
and separately periodic kernels. Literal full cuts independently check
the block identities. Small abelian 2-group tests check the stated scope.
The optional exhaustive mode also checks all 65,536
binary invariant tables on two-bit labels, every bidegree inequality, and
the minimum opposite-cut midpoint price. The exhaustive two-bit calculation
uses the proved block representation; the named examples are separately
checked on the literal full matrices.
The exhaustive mode also checks all 65,536 collections of four binary
circulant blocks at cyclic order four and their finite midpoint minimum.

These finite calculations do not prove the all-parameter theorem, the
extension to arbitrary characteristic-two fields, or a factoring bound.
"""

import argparse
import json
from itertools import product
from math import comb, gcd
from random import Random


def binary_rank(rows):
    """Rank over F_2 of integer-encoded rows, by exact elimination."""
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length() - 1
            if pivot in pivots:
                value ^= pivots[pivot]
            else:
                pivots[pivot] = value
                break
    return len(pivots)


def convolution_rank(k, word):
    """Literal convolution matrix q(x+y) on F_2^k."""
    m = 1 << k
    return binary_rank(
        sum(((word >> (x ^ y)) & 1) << y for y in range(m))
        for x in range(m)
    )


def full_cut_ranks(k, value):
    """Literal m^2-square flattenings for [x+u=b+y] value(x,g,z).

    First cut: rows (x,y), columns (b,u).
    Second cut: rows (x,u), columns (b,y).
    Here g=x+y and z=x+u, with XOR as addition.
    """
    m = 1 << k
    first, second = [], []
    for x in range(m):
        for y in range(m):
            first.append(sum(
                (int((x ^ u) == (b ^ y)) * value(x, x ^ y, x ^ u))
                << (b * m + u)
                for b in range(m) for u in range(m)
            ))
        for u in range(m):
            second.append(sum(
                (int((x ^ u) == (b ^ y)) * value(x, x ^ y, x ^ u))
                << (b * m + y)
                for b in range(m) for y in range(m)
            ))
    return binary_rank(first), binary_rank(second)


def invariant_value(k, table):
    m = 1 << k
    return lambda x, g, z: (table >> (g * m + z)) & 1


def block_ranks(k, table, convolution_ranks):
    m = 1 << k
    first = sum(
        convolution_ranks[(table >> (g * m)) & ((1 << m) - 1)]
        for g in range(m)
    )
    second = sum(
        convolution_ranks[sum(
            ((table >> (g * m + z)) & 1) << g for g in range(m)
        )]
        for z in range(m)
    )
    return first, second


def bidegree_ranks(k, table):
    """Boolean Moebius transform, then literal coefficient-matrix ranks."""
    m = 1 << k
    polynomial = [(table >> j) & 1 for j in range(m * m)]
    for bit in range(2 * k):
        for j in range(m * m):
            if (j >> bit) & 1:
                polynomial[j] ^= polynomial[j ^ (1 << bit)]
    result = []
    for h in range(k + 1):
        rows = [s for s in range(m) if s.bit_count() == h]
        columns = [t for t in range(m) if t.bit_count() == k - h]
        result.append(binary_rank(
            sum(polynomial[s * m + t] << j for j, t in enumerate(columns))
            for s in rows
        ))
    return tuple(result)


def all_invariant_tables(k, check_every_literal=False):
    m = 1 << k
    convolution_ranks = tuple(convolution_rank(k, w) for w in range(1 << m))
    endpoint = sum(1 << (g * m + g) for g in range(m))
    best_price, best_table = m * m + 1, None
    count = 1 << (m * m)
    for table in range(count):
        first, second = block_ranks(k, table, convolution_ranks)
        if k == 1 and table:
            assert first * second >= 4
        if check_every_literal:
            assert (first, second) == full_cut_ranks(k, invariant_value(k, table))
        for h, dimension in enumerate(bidegree_ranks(k, table)):
            assert first >= (1 << (k - h)) * dimension, (k, table, h, "row")
            assert second >= (1 << h) * dimension, (k, table, h, "column")
        complementary_column = block_ranks(k, table ^ endpoint, convolution_ranks)[1]
        price = max(first, complementary_column)
        if price < best_price:
            best_price, best_table = price, table
    assert best_price == {1: 1, 2: 4}[k]
    first_pair = full_cut_ranks(k, invariant_value(k, best_table))
    second_pair = full_cut_ranks(k, invariant_value(k, best_table ^ endpoint))
    assert (first_pair, second_pair) == {
        1: ((1, 4), (4, 1)),
        2: ((4, 16), (16, 4)),
    }[k]
    return {
        "k": k, "tables": count, "minimum_midpoint": best_price,
        "first_minimizer_table": best_table,
        "literal_minimizer_ranks": [first_pair, second_pair],
    }


def literal_witnesses():
    cases = [
        ("constant", lambda x, g, z: 1, (4, 4)),
        ("g_0", lambda x, g, z: g & 1, (2, 8)),
        ("g_0*z_1+g_1*z_0",
         lambda x, g, z: ((g & 1) * ((z >> 1) & 1))
         ^ (((g >> 1) & 1) * (z & 1)), (6, 6)),
        ("endpoint", lambda x, g, z: int(g == z), (16, 16)),
        ("origin_hyperplane_endpoint",
         lambda x, g, z: int((x & 1) == 0) * int(g == z), (8, 8)),
        ("origin_spike_endpoint",
         lambda x, g, z: int(x == 0) * int(g == z), (4, 4)),
    ]
    result = {}
    for name, value, expected in cases:
        actual = full_cut_ranks(2, value)
        assert actual == expected, (name, actual, expected)
        result[name] = actual
    # A=(1+g_0)(1+g_1+z_1), E-A=z_0(1+g_1+z_1).
    first = lambda x, g, z: (1 ^ (g & 1)) * (1 ^ ((g >> 1) & 1) ^ ((z >> 1) & 1))
    second = lambda x, g, z: (z & 1) * (1 ^ ((g >> 1) & 1) ^ ((z >> 1) & 1))
    assert all((first(0, g, z) ^ second(0, g, z)) == int(g == z)
               for g in range(4) for z in range(4))
    assert full_cut_ranks(2, first) == (4, 16)
    assert full_cut_ranks(2, second) == (16, 4)
    result["factored_midpoint_split"] = [(4, 16), (16, 4)]
    return result


def f4_multiply(a, b):
    """Two-bit F_4 representation with omega^2+omega+1=0."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return result


def odd_cyclic_checks():
    """All binary 3-by-3 matrices, literal full cuts and F_4 transform."""
    omega_powers = (1, 2, 3)
    assert f4_multiply(2, 2) == 3
    assert f4_multiply(2, 3) == 1
    assert 1 ^ 2 ^ 3 == 0
    examples = {}
    best = (10, None, None)
    identity_word = sum(1 << (3 * i + i) for i in range(3))
    names = {0: "zero", identity_word: "identity", (1 << 9) - 1: "all_ones"}
    for table in range(1 << 9):
        matrix = tuple(tuple((table >> (3 * a + b)) & 1 for b in range(3))
                       for a in range(3))
        rank_m = binary_rank(sum(value << j for j, value in enumerate(row))
                             for row in matrix)

        def tensor(x, u, b, y):
            if (x + u - b - y) % 3:
                return 0
            return matrix[(2 * (x - u)) % 3][(2 * (b - y)) % 3]

        first, opposite, complementary = [], [], []
        for x in range(3):
            for y in range(3):
                first.append(sum(tensor(x, u, b, y) << (3 * b + u)
                                 for b in range(3) for u in range(3)))
                complementary.append(sum(
                    (int(x == b and u == y) ^ tensor(x, u, b, y)) << (3 * b + u)
                    for b in range(3) for u in range(3)
                ))
            for u in range(3):
                opposite.append(sum(tensor(x, u, b, y) << (3 * b + y)
                                    for b in range(3) for y in range(3)))
        row_rank = binary_rank(first)
        column_rank = binary_rank(opposite)
        complementary_row_rank = binary_rank(complementary)
        transform = []
        for q in range(3):
            for nu in range(3):
                value = 0
                for z in range(3):
                    value ^= f4_multiply(
                        matrix[(q + z) % 3][(q - z) % 3],
                        omega_powers[(-2 * nu * z) % 3],
                    )
                transform.append(value)
        defects = sum(value != 1 for value in transform)
        assert column_rank == 3 * rank_m, (table, "column normalization")
        assert complementary_row_rank == defects, (table, "row normalization")
        # Integer form of (2r+1)(1+B/2) >= 2.
        assert (2 * rank_m + 1) * (2 + defects) >= 4, (table, "inequality")
        midpoint = max(column_rank, complementary_row_rank)
        if midpoint < best[0]:
            best = (midpoint, table, (rank_m, defects))
        if table in names:
            examples[names[table]] = {
                "rank_M": rank_m, "R_S": row_rank, "C_S": column_rank,
                "R_E_minus_S": complementary_row_rank, "B": defects,
                "W_values_row_major": transform,
            }
    assert examples["zero"]["rank_M"] == 0 and examples["zero"]["B"] == 9
    assert examples["identity"]["rank_M"] == 3 and examples["identity"]["B"] == 0
    assert examples["all_ones"]["rank_M"] == 1 and examples["all_ones"]["B"] == 6
    assert best[0] == 3
    return {"binary_matrices": 512, "examples": examples,
            "minimum_midpoint": best[0], "first_minimizer_table": best[1],
            "first_minimizer_rank_and_defects": best[2]}


def finite_rank(matrix, field_order=2):
    """Exact rank over F_2 or F_4; addition is XOR in either encoding."""
    if field_order == 2:
        return binary_rank(sum(value << j for j, value in enumerate(row))
                           for row in matrix)
    assert field_order == 4
    pivots = {}
    for source in matrix:
        row = list(source)
        for j in range(len(row)):
            value = row[j]
            if not value:
                continue
            if j in pivots:
                pivot = pivots[j]
                row = [a ^ f4_multiply(value, b)
                       for a, b in zip(row, pivot)]
            else:
                inverse = f4_multiply(value, value)
                pivots[j] = [f4_multiply(inverse, a) for a in row]
                break
    return len(pivots)


def even_block_costs(blocks, field_order=2):
    """All shift blocks F_a and all total-sum blocks K_c."""
    m = len(blocks)
    opposite = [
        [[int(u == v) ^ blocks[(c-u-v) % m][u][v]
          for v in range(m)] for u in range(m)]
        for c in range(m)
    ]
    first_ranks = [finite_rank(block, field_order) for block in blocks]
    opposite_ranks = [finite_rank(block, field_order) for block in opposite]
    return sum(first_ranks), sum(opposite_ranks), opposite, first_ranks


def even_literal_costs(blocks, field_order=2):
    """Literal R(A), C(E-A), using the manuscript's four-leg indices."""
    m = len(blocks)

    def value(x, u, b, y):
        return (blocks[(x-y) % m][y][u]
                if (x+u-b-y) % m == 0 else 0)

    first = [[value(x, u, b, y)
              for b in range(m) for u in range(m)]
             for x in range(m) for y in range(m)]
    second = [[int(x == b and u == y) ^ value(x, u, b, y)
               for b in range(m) for y in range(m)]
              for x in range(m) for u in range(m)]
    return finite_rank(first, field_order), finite_rank(second, field_order)


def common_period(blocks, period):
    m = len(blocks)
    return all(block[u][v] == block[(u+period) % m][(v+period) % m]
               for block in blocks for u in range(m) for v in range(m))


def separate_period(blocks, period):
    m = len(blocks)
    return all(block[u][v] == block[(u+period) % m][v]
               == block[u][(v+period) % m]
               for block in blocks for u in range(m) for v in range(m))


def check_even_case(blocks, period, field_order=2, literal=True):
    m = len(blocks)
    assert m & (m-1) == 0 and m % period == 0
    assert common_period(blocks, period)
    first, second, opposite, first_ranks = even_block_costs(blocks, field_order)
    if literal:
        assert (first, second) == even_literal_costs(blocks, field_order)
    length = m // period
    assert first + second >= m
    assert 32 * period * max(first, second)**2 >= m**3
    if length >= 4:
        quarter = m // 4
        bad = [a for a, block in enumerate(blocks)
               if any(block[u][v] != block[(u+quarter) % m][(v-quarter) % m]
                      for u in range(m) for v in range(m))]
        assert all(first_ranks[a] >= length // 2 + 1 for a in bad)
        assert first >= (length // 2 + 1) * len(bad)
        assert 4 * second * (len(bad)+1) >= m * (m-len(bad))
    for exponent in range(m.bit_length()):
        other_period = 1 << exponent
        if common_period(opposite, other_period):
            denominator = min(m, 2 * max(period, other_period))
            assert (first + second) * denominator >= m*m
    if all(rank <= 1 for rank in first_ranks):
        assert separate_period(blocks, period)
    if separate_period(blocks, period):
        assert 2 * second >= m * (m-gcd(m, 2*period))
    return first, second


def random_periodic_blocks(m, period, rng, field_order):
    """Independent values for every key, origin phase, and difference."""
    seeds = [[[rng.randrange(field_order) for _ in range(m)]
              for _ in range(period)] for _ in range(m)]
    return [[[seeds[a][u % period][(v-u) % m]
              for v in range(m)] for u in range(m)] for a in range(m)]


def random_dual_period_blocks(m, d, e, rng, field_order):
    """Orbit generation imposes F-period d and the exact K-period e.

    The second generator is (a,u,v) -> (a-2e,u+e,v+e), as required
    by K_c(u+e,v+e)=K_c(u,v). Values on distinct orbits are independent.
    """
    assigned = {}
    for start in product(range(m), repeat=3):
        if start in assigned:
            continue
        value = rng.randrange(field_order)
        stack = [start]
        assigned[start] = value
        while stack:
            a, u, v = stack.pop()
            for target in ((a, (u+d) % m, (v+d) % m),
                           ((a-2*e) % m, (u+e) % m, (v+e) % m)):
                if target not in assigned:
                    assigned[target] = value
                    stack.append(target)
    return [[[assigned[a, u, v] for v in range(m)]
             for u in range(m)] for a in range(m)]


def even_cyclic_checks():
    rng = Random(4622026)
    counts = {"common_period": 0, "dual_period": 0,
              "separate_period": 0, "rank_one": 0, "larger_blocks": 0}
    for field_order in (2, 4):
        for m in (1, 2, 4, 8):
            for exponent in range(m.bit_length()):
                d = 1 << exponent
                for _ in range(3):
                    blocks = random_periodic_blocks(m, d, rng, field_order)
                    check_even_case(blocks, d, field_order)
                    counts["common_period"] += 1
        for m in (4, 8):
            for d in (1, m//2, m):
                for e in (1, m//2, m):
                    blocks = random_dual_period_blocks(m, d, e, rng, field_order)
                    _, _, opposite, _ = even_block_costs(blocks, field_order)
                    assert common_period(opposite, e)
                    check_even_case(blocks, d, field_order)
                    counts["dual_period"] += 1
            for d in (1, 2, m):
                seed = [[[rng.randrange(field_order) for _ in range(d)]
                         for _ in range(d)] for _ in range(m)]
                blocks = [[[seed[a][u % d][v % d] for v in range(m)]
                           for u in range(m)] for a in range(m)]
                assert separate_period(blocks, d)
                check_even_case(blocks, d, field_order)
                counts["separate_period"] += 1
                left = [[rng.randrange(field_order) for _ in range(d)]
                        for _ in range(m)]
                right = [[rng.randrange(field_order) for _ in range(d)]
                         for _ in range(m)]
                blocks = [[[f4_multiply(left[a][u % d], right[a][v % d])
                            for v in range(m)] for u in range(m)] for a in range(m)]
                assert all(finite_rank(block, field_order) <= 1 for block in blocks)
                check_even_case(blocks, d, field_order)
                counts["rank_one"] += 1
    for d in (1, 2, 4, 8, 16):
        check_even_case(random_periodic_blocks(16, d, rng, 2), d, literal=False)
        counts["larger_blocks"] += 1
    examples = {}
    for m in (4, 8):
        blocks = [[[int(a == 0) for _ in range(m)]
                   for _ in range(m)] for a in range(m)]
        costs = check_even_case(blocks, 1)
        assert costs == (1, m*(m-1)//2)
        examples[f"one_constant_key_m{m}"] = costs
    m = 4
    blocks = [[[int(a < 2 and (v-u) % 2 == 0) for v in range(m)]
               for u in range(m)] for a in range(m)]
    costs = check_even_case(blocks, 1)
    assert costs == (4, 4)
    _, _, opposite, _ = even_block_costs(blocks)
    assert common_period(opposite, 2) and not common_period(opposite, 1)
    assert opposite == [[[int((u % 2) == (v % 2) == int(c < 2))
                           for v in range(m)] for u in range(m)] for c in range(m)]
    examples["four_position_split"] = costs
    return {"seeded_cases": counts, "examples": examples}


def abelian_two_group_checks():
    rng = Random(462385)
    cases = 0
    for moduli in ((4, 2), (4, 4)):
        labels = list(product(*(range(n) for n in moduli)))
        address = {x: i for i, x in enumerate(labels)}
        m = len(labels)
        difference = [[address[tuple((x-y) % n for x, y, n in zip(u, v, moduli))]
                       for v in labels] for u in labels]
        for field_order in (2, 4):
            for _ in range(3):
                kernels = [[rng.randrange(field_order) for _ in range(m)]
                           for _ in range(m)]
                first = sum(finite_rank(
                    [[kernels[a][difference[u][v]] for v in range(m)]
                     for u in range(m)], field_order) for a in range(m))
                second = 0
                for c in labels:
                    block = []
                    for u, x in enumerate(labels):
                        row = []
                        for v, y in enumerate(labels):
                            a = address[tuple((z-i-j) % n
                                              for z, i, j, n in zip(c, x, y, moduli))]
                            row.append(int(u == v) ^ kernels[a][difference[u][v]])
                        block.append(row)
                    second += finite_rank(block, field_order)
                exponent = max(moduli)
                assert 32 * max(first, second)**2 >= m*m*exponent
                k = len(moduli)
                h = 1 << k
                assert first + second >= (m//h) * (1 << (k//2)) * comb(k, k//2)
                cases += 1
    support = {0, 3, 6, 7, 9, 10, 12, 13}
    polynomial = [int(i in support) for i in range(16)]
    for bit in (1, 2, 4, 8):
        for i in range(16):
            if i & bit:
                polynomial[i] ^= polynomial[i ^ bit]
    degree = max(i.bit_count() for i, c in enumerate(polynomial) if c)
    group_rank = binary_rank(
        sum(int(4*((x-u) % 4) + ((y-v) % 4) in support) << (4*u+v)
            for u in range(4) for v in range(4))
        for x in range(4) for y in range(4)
    )
    assert (degree, group_rank) == (2, 3)
    return {"seeded_cases": cases,
            "Z4_squared_counterexample": {"Boolean_degree": degree,
                                            "group_convolution_rank": group_rank}}


def all_four_position_circulants():
    """All binary invariant cyclic-order-four tables, using exact block ranks."""
    m = 4
    ranks = [binary_rank(
        sum(((word >> ((v-u) % m)) & 1) << v for v in range(m))
        for u in range(m)) for word in range(16)]
    best, witness = 17, None
    for encoded in range(1 << 16):
        words = [(encoded >> (4*a)) & 15 for a in range(m)]
        first = sum(ranks[w] for w in words)
        second = sum(binary_rank(
            sum((int(u == v) ^ ((words[(c-u-v) % m] >> ((v-u) % m)) & 1)) << v
                for v in range(m)) for u in range(m)) for c in range(m))
        bad = sum(any(((word >> j) ^ (word >> ((j+2) % m))) & 1
                      for j in range(m)) for word in words)
        assert first >= 3 * bad
        assert 4 * second * (bad+1) >= m * (m-bad)
        assert 32 * max(first, second)**2 >= m**3
        if max(first, second) < best:
            best, witness = max(first, second), words
    assert best == 4 and witness == [5, 5, 0, 0]
    return {"collections": 65536, "minimum_midpoint": best,
            "first_minimizer_circulant_words": witness}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true",
                        help="also enumerate all binary two-bit and cyclic-order-four invariant tables")
    args = parser.parse_args()
    results = {"literal_witnesses": literal_witnesses(),
               "odd_cyclic_normalization": odd_cyclic_checks(),
               "even_cyclic": even_cyclic_checks(),
               "abelian_two_groups": abelian_two_group_checks(),
               "invariant_enumerations": [all_invariant_tables(1, True)]}
    if args.exhaustive:
        results["invariant_enumerations"].append(all_invariant_tables(2))
        results["even_cyclic_exhaustive"] = all_four_position_circulants()
    results["status"] = "all requested exact checks passed"
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
