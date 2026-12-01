"""Exact checks for characteristic-two finite-group crossing obstructions.

Python standard library only. Run:
    python3 crossing-obstruction-checks.py
    python3 crossing-obstruction-checks.py --exhaustive

The default checks construct literal full four-tensor flattenings for the
named witnesses and compare all sixteen one-bit invariant tables with their
convolution blocks. It also checks the literal full cuts and F_4 Wigner
normalization for all 512 binary 3-by-3 matrices on cyclic labels mod 3.
The optional exhaustive mode also checks all 65,536
binary invariant tables on two-bit labels, every bidegree inequality, and
the minimum opposite-cut midpoint price. The exhaustive two-bit calculation
uses the proved block representation; the named examples are separately
checked on the literal full matrices.

These finite calculations do not prove the all-parameter theorem, the
extension to arbitrary characteristic-two fields, or a factoring bound.
"""

import argparse
import json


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true",
                        help="also enumerate all 65,536 two-bit invariant tables")
    args = parser.parse_args()
    results = {"literal_witnesses": literal_witnesses(),
               "odd_cyclic_normalization": odd_cyclic_checks(),
               "invariant_enumerations": [all_invariant_tables(1, True)]}
    if args.exhaustive:
        results["invariant_enumerations"].append(all_invariant_tables(2))
    results["status"] = "all requested exact checks passed"
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
