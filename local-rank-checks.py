#!/usr/bin/env python3
"""Exact finite controls for local-plane and bilinear-observation obstructions.

Standard library only.  No network, downloaded code, installations or writes.
All ranks below are Gaussian-elimination ranks over F4, not numerical ranks.

The phase/Bell dictionary is independently reconstructed from its entries; its
conventions agree with the project's earlier affine-minrank-checks.py.  The
elementary finite-field arithmetic is restated here to keep this file standalone.
The all-parameter mathematical proof is in the accompanying manuscript.  These
finite checks are implementation controls and do not prove an asymptotic theorem
or a factoring algorithm.

Run: python3 local-rank-checks.py
"""

import itertools
import json
import random


MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)
OMEGA = (1, 2, 3)


def xor_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def rank(matrix):
    """Exact row rank over F4, with no inferred or generic-rank shortcuts."""
    basis = {}
    for source in matrix:
        row = list(source)
        for j in range(len(row)):
            value = row[j]
            if not value:
                continue
            if j not in basis:
                mult = MUL[INV[value]]
                basis[j] = [mult[x] for x in row]
                break
            mult = MUL[value]
            target = basis[j]
            row = [x ^ mult[y] for x, y in zip(row, target)]
    return len(basis)


def product(left, right):
    columns = list(zip(*right))
    return [[xor_sum(MUL[a][b] for a, b in zip(row, col))
             for col in columns] for row in left]


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + unit for row, unit in zip(matrix, eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        mult = MUL[INV[rows[j][j]]]
        rows[j] = [mult[x] for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                mult = MUL[rows[i][j]]
                rows[i] = [a ^ mult[b] for a, b in zip(rows[i], rows[j])]
    assert [row[:n] for row in rows] == eye(n)
    return [row[n:] for row in rows]


def linear_combination(coefficients, matrices):
    n = len(matrices[0])
    result = [[0] * n for _ in range(n)]
    for coefficient, matrix in zip(coefficients, matrices):
        if coefficient:
            mult = MUL[coefficient]
            for i, row in enumerate(matrix):
                result[i] = [a ^ mult[b] for a, b in zip(result[i], row)]
    return result


def add3(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def scale3(a, x):
    return tuple(a * value % 3 for value in x)


def dot3(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


class PhaseChart:
    """T(a,k)e_y=omega^[k dot (a/2-y)] e_(a-y), over F4."""

    def __init__(self, n):
        self.n = n
        self.points = list(itertools.product(range(3), repeat=n))
        self.index = {point: i for i, point in enumerate(self.points)}
        self.m = len(self.points)
        self.keys = list(itertools.product(self.points, repeat=2))

    def inverse_profile(self, profile):
        """Literal sum of profile(a,k) T(a,k), from the phase entries."""
        matrix = [[0] * self.m for _ in range(self.m)]
        for (a, k), coefficient in profile.items():
            if not coefficient:
                continue
            mult = MUL[coefficient]
            for j, y in enumerate(self.points):
                x = add3(a, scale3(2, y))
                exponent = dot3(k, add3(scale3(2, a), scale3(2, y)))
                matrix[self.index[x]][j] ^= mult[OMEGA[exponent]]
        return matrix

    def profile(self, matrix):
        """Literal tr(R T(a,k)); the inverse is not presumed correct."""
        result = {}
        for a, k in self.keys:
            result[a, k] = xor_sum(
                MUL[matrix[i][self.index[add3(a, scale3(2, x))]]][
                    OMEGA[dot3(k, add3(scale3(2, a), scale3(2, x)))]]
                for i, x in enumerate(self.points))
        return result

    def physical_cuts(self, profile):
        """Build both full m^2-by-m^2 cuts from literal Bell projectors."""
        m, order = self.m, self.m * self.m
        row_cut = [[0] * order for _ in range(order)]
        # Bell vector sum_t omega^(k.t)|t+a,t>, dual has negative phase.
        for a, k in self.keys:
            coefficient = 1 ^ profile[a, scale3(2, k)]
            if not coefficient:
                continue
            mult = MUL[coefficient]
            for t in self.points:
                i = m * self.index[add3(t, a)] + self.index[t]
                for s in self.points:
                    j = m * self.index[add3(s, a)] + self.index[s]
                    row_cut[i][j] ^= mult[OMEGA[dot3(k, add3(t, scale3(2, s)))]]
        column_cut = [[0] * order for _ in range(order)]
        for x, u, v, y in itertools.product(range(m), repeat=4):
            column_cut[m*x+u][m*v+y] = (
                int(x == v and u == y) ^ row_cut[m*x+y][m*v+u])
        return row_cut, column_cut

    def check_physical(self, profile):
        matrix = self.inverse_profile(profile)
        assert self.profile(matrix) == profile
        row_cut, column_cut = self.physical_cuts(profile)
        m = self.m
        # Literal center/difference permutation, (c,t) -> (c+t,c-t).
        centers = [[m * self.index[add3(c, t)] +
                    self.index[add3(c, scale3(2, t))] for t in self.points]
                   for c in self.points]
        for c, d, i, j in itertools.product(range(m), repeat=4):
            assert column_cut[centers[c][i]][centers[d][j]] == (
                matrix[i][j] if c == d else 0)
        r, b = rank(matrix), sum(value != 1 for value in profile.values())
        actual_row, actual_column = rank(row_cut), rank(column_cut)
        assert actual_row == b
        assert actual_column == m*r
        return {"m": m, "rank_R": r, "B": b,
                "complete_first_cut": actual_row,
                "complete_opposite_complement_cut": actual_column}


def bilinear_observation(a, k, h, b):
    return tuple(dot3(a[i*h:(i+1)*h], k[i*h:(i+1)*h]) for i in range(b))


def prepare_bilinear(h, b):
    chart = PhaseChart(h*b)
    labels = list(itertools.product(range(3), repeat=b))
    observations = {key: bilinear_observation(*key, h, b) for key in chart.keys}
    matrices = [chart.inverse_profile({key: int(observations[key] == z)
                for key in chart.keys}) for z in labels]
    return chart, labels, observations, matrices


def check_bilinear_profile(values, data, h, b, physical=False):
    chart, labels, observations, matrices = data
    function = dict(zip(labels, values))
    matrix = linear_combination(values, matrices)
    # Independently transform the assembled ordinary matrix back to its symbol.
    profile = {key: function[z] for key, z in observations.items()}
    assert chart.profile(matrix) == profile
    ordinary = rank(matrix)
    diagonal_lower = 0
    for y in itertools.product(range(2), repeat=b):
        diagonal = xor_sum(function[z] for z in labels
                           if all(zi == 0 or yi for zi, yi in zip(z, y)))
        diagonal_lower += (3**h - 1)**sum(y) * int(bool(diagonal))
    D, m = 3**h, chart.m
    n0, n1 = D*(D+2)//3, D*(D-1)//3
    weighted_bad = sum((n1**sum(zi != 0 for zi in z)) *
                       (n0**sum(zi == 0 for zi in z))
                       for z, value in function.items() if value != 1)
    bad = sum(value != 1 for value in profile.values())
    assert weighted_bad == bad
    assert ordinary >= diagonal_lower
    assert m*ordinary + bad >= n0**b
    result = {"rank_R": ordinary, "diagonal_rank_lower": diagonal_lower,
              "B": bad, "actual_price": m*ordinary+bad,
              "theorem_price_lower": n0**b}
    if physical:
        result["physical"] = chart.check_physical(profile)
    return result


def check_common_flag(D):
    u, v = [1]*D, [1]+[0]*(D-1)
    A = [[MUL[x][y] for y in v] for x in u]
    B = [[MUL[x][y] for y in u] for x in v]
    columns = [[int(i == 1 or i == j) for i in range(D)] for j in range(2, D)]
    columns.extend((u, [int(i == 1) for i in range(D)]))
    basis = [list(row) for row in zip(*columns)]
    basis_inverse = inverse(basis)
    diagonal = [0]*(D-2)+[1, 0]
    for matrix in (A, B):
        triangular = product(product(basis_inverse, matrix), basis)
        assert [triangular[i][i] for i in range(D)] == diagonal
        assert all(not triangular[i][j] for i in range(D) for j in range(i))
    assert product(A, B) != product(B, A)
    return {"D": D, "common_diagonal": diagonal, "noncommuting": True}


def permutation_matrix(points, transform):
    index = {point: i for i, point in enumerate(points)}
    matrix = [[0]*len(points) for _ in points]
    for j, point in enumerate(points):
        matrix[index[transform(point)]][j] = 1
    return matrix


def check_two_shears():
    chart = PhaseChart(3)
    labels = list(itertools.product(range(3), repeat=2))
    observations = {(a, k): (a[1]*k[0] % 3, a[2]*k[1] % 3)
                    for a, k in chart.keys}
    modes = {}
    for t, s in labels:
        profile = {key: OMEGA[(t*z[0]+s*z[1]) % 3]
                   for key, z in observations.items()}
        actual = chart.inverse_profile(profile)
        # Cayley (I+2C^t)^(-1)(I-2C^t), C^t=t E12+s E23.
        expected = permutation_matrix(chart.points, lambda x, t=t, s=s:
            ((x[0]-t*x[1]+2*t*s*x[2]) % 3,
             (x[1]-s*x[2]) % 3, x[2]))
        assert actual == expected
        assert chart.profile(actual) == profile
        modes[t, s] = actual
    P, Q = modes[1, 0], modes[0, 1]
    commutator = product(product(product(P, Q), inverse(P)), inverse(Q))
    expected = permutation_matrix(chart.points,
                                  lambda x: ((x[0]+x[2]) % 3, x[1], x[2]))
    assert commutator == expected
    assert product(product(commutator, commutator), commutator) == eye(27)
    eigen_ranks = []
    for scalar in (1, 2, 3):
        difference = linear_combination((1, scalar), (commutator, eye(27)))
        eigen_ranks.append(rank(difference))
    assert eigen_ranks == [12, 21, 21]
    # Orbit classes are zero and last-nonzero-coordinate/value pairs.
    def orbit_label(x):
        nonzero = [i for i, v in enumerate(x) if v]
        return (max(nonzero), x[max(nonzero)]) if nonzero else (-1, 0)
    orbits = {}
    for x in chart.points:
        orbits.setdefault(orbit_label(x), []).append(chart.index[x])
    assert sorted(map(len, orbits.values())) == [1, 1, 1, 3, 3, 9, 9]
    orbit_vectors = [[int(i in orbit) for i in range(27)] for orbit in orbits.values()]
    assert rank(orbit_vectors) == 7
    for matrix in modes.values():
        for vector in orbit_vectors:
            assert [xor_sum(MUL[x][y] for x, y in zip(row, vector))
                    for row in matrix] == vector
    zero_fibre = sum(z == (0, 0) for z in observations.values())
    assert zero_fibre == 225
    indicator_matrices = [chart.inverse_profile({key: int(z == label)
                          for key, z in observations.items()}) for label in labels]
    minimum_rank_with_unit_origin = 27
    count = 0
    # All binary profiles of the two observations: 2^9 complete functions.
    for values in itertools.product(range(2), repeat=9):
        matrix = linear_combination(values, indicator_matrices)
        r = rank(matrix)
        function = dict(zip(labels, values))
        bad = sum(function[z] != 1 for z in observations.values())
        if function[0, 0] == 1:
            assert r >= 7
            minimum_rank_with_unit_origin = min(minimum_rank_with_unit_origin, r)
        else:
            assert bad >= 225
        assert 27*r+bad >= 189
        count += 1
    return {"matrix_size": 27, "actual_character_modes": 9,
            "commutator_minus_1_omega_omega_squared_ranks": eigen_ranks,
            "commutator_fixed_points": 9, "commutator_three_cycles": 6,
            "orbit_sizes": sorted(map(len, orbits.values())),
            "zero_observation_fibre": zero_fibre,
            "exhaustive_binary_functions": count,
            "minimum_rank_among_binary_unit_origin_functions": minimum_rank_with_unit_origin}


def run_bilinear_checks():
    results = {"field": "F4=F2[omega]/(omega^2+omega+1); encodings 0,1,2=omega,3=omega^2"}
    results["common_flags"] = [check_common_flag(D) for D in (3, 9, 27)]
    one = prepare_bilinear(1, 1)
    minimum, minimizers = None, []
    one_count = 0
    for values in itertools.product(range(4), repeat=3):
        result = check_bilinear_profile(values, one, 1, 1, physical=True)
        price = result["actual_price"]
        if minimum is None or price < minimum:
            minimum, minimizers = price, [list(values)]
        elif price == minimum:
            minimizers.append(list(values))
        one_count += 1
    assert minimum == 7 and sorted(minimizers) == [[1, 2, 3], [1, 3, 2]]
    results["one_block_D3_exhaustive"] = {
        "profiles": one_count, "all_have_literal_9_by_9_physical_ranks": True,
        "minimum_actual_price": minimum, "minimizers_values_at_0_1_2": minimizers,
        "each_minimizer_rank_R": 1, "each_minimizer_B": 4,
        "theorem_price_lower": 5}

    larger = prepare_bilinear(2, 1)
    for values in itertools.product(range(4), repeat=3):
        check_bilinear_profile(values, larger, 2, 1)
    results["one_block_D9_exhaustive"] = {"profiles": 64, "theorem_price_lower": 33}

    two = prepare_bilinear(1, 2)
    for values in itertools.product(range(2), repeat=9):
        check_bilinear_profile(values, two, 1, 2)
    generator = random.Random(385)
    for _ in range(64):
        check_bilinear_profile([generator.randrange(4) for _ in range(9)], two, 1, 2)
    labels = two[1]
    interacting = [int(z != (0, 0)) for z in labels]
    example = check_bilinear_profile(interacting, two, 1, 2, physical=True)
    assert example["rank_R"] == 6 and example["B"] == 25
    assert example["diagonal_rank_lower"] == 0
    results["two_blocks_D3"] = {
        "exhaustive_binary_profiles": 512, "seeded_F4_profiles": 64, "seed": 385,
        "interacting_F_equals_1_plus_delta_00": example}

    # Independently chosen, entirely unrestricted phase arrays test the Bell
    # dictionary without imposing any observation theorem or its conclusions.
    arbitrary = []
    for n in (1, 2):
        chart = PhaseChart(n)
        for label, profile in (
            ("zero", dict.fromkeys(chart.keys, 0)),
            ("one", dict.fromkeys(chart.keys, 1)),
            ("seeded_arbitrary", {key: generator.randrange(4) for key in chart.keys})):
            record = chart.check_physical(profile)
            record["profile"] = label
            arbitrary.append(record)
    results["unrestricted_literal_Bell_checks"] = arbitrary
    results["two_shear_failure_and_repair"] = check_two_shears()
    return results


def physical_other_cut(row_matrix, m):
    """Reshape the literal table T(x,u;b,y), without any rank identity."""
    return [[row_matrix[m*x+y][m*v+u]
             for v in range(m) for y in range(m)]
            for x in range(m) for u in range(m)]


def subtract_identity(matrix):
    return [[value ^ int(i == j) for j, value in enumerate(row)]
            for i, row in enumerate(matrix)]


def two_piece_price_at_least(a, b, cube):
    """Exactly compare sqrt(a)+sqrt(b) with sqrt(cube), using integers."""
    residual = cube - a - b
    return residual <= 0 or 4*a*b >= residual*residual


def run_plane_checks():
    # All 2^16 four-leg binary tensors at m=2, not selected low-rank ones.
    # The all-field statement is proved in the manuscript; these base-field
    # matrices have unchanged ranks over F4 by the nonzero-minor criterion.
    histogram = {}
    for word in range(1 << 16):
        row = [[(word >> (4*i+j)) & 1 for j in range(4)] for i in range(4)]
        col = physical_other_cut(row, 2)
        r, c = rank(row), rank(col)
        r1, c1 = rank(subtract_identity(row)), rank(subtract_identity(col))
        assert two_piece_price_at_least(r*c, r1*c1, 2**3)
        for q in range(3):
            assert c1 >= q*(2-r*q)
            assert r >= q*(2-c1*q)
        if r and c1:
            assert 9*r*c1 >= 2*2**2
        key = (r, c, r1, c1)
        histogram[key] = histogram.get(key, 0) + 1

    # Literal table on two sites.  These four basis words span fixed local
    # planes; allowing all four coefficients includes coupled masks.
    m = 4
    basis = []
    for first, second in itertools.product(range(2), repeat=2):
        matrix = [[0]*16 for _ in range(16)]
        for x, u, v, y in itertools.product(range(m), repeat=4):
            value = 1
            for digit, choice in enumerate((first, second)):
                shift = 1-digit
                xx, uu, vv, yy = [(a >> shift) & 1 for a in (x, u, v, y)]
                value &= int((xx == yy and uu == vv) if choice
                             else (xx == vv and uu == yy))
            matrix[m*x+y][m*v+u] = value
        basis.append(matrix)
    assert basis[0] == eye(16)
    for coefficients in itertools.product(range(4), repeat=4):
        row = linear_combination(coefficients, basis)
        col = physical_other_cut(row, m)
        a = rank(row)*rank(col)
        b = rank(subtract_identity(row))*rank(subtract_identity(col))
        assert two_piece_price_at_least(a, b, m**3)

    crossing_partner = [[int(x == y and u == v)
                         for v in range(2) for u in range(2)]
                        for x in range(2) for y in range(2)]
    cross_col = physical_other_cut(crossing_partner, 2)
    one_example = (rank(crossing_partner), rank(cross_col),
                   rank(subtract_identity(crossing_partner)),
                   rank(subtract_identity(cross_col)))
    assert one_example == (1, 4, 4, 1)
    coupled = basis[3]
    coupled_col = physical_other_cut(coupled, 4)
    two_example = (rank(coupled), rank(coupled_col),
                   rank(subtract_identity(coupled)),
                   rank(subtract_identity(coupled_col)))
    assert two_example == (1, 16, 16, 6)
    # The unrelated-pencil failure uses integer comparison, not rounding.
    assert 4*(4**2-1) < 4**3
    return {
        "one_site_binary_tensors_exhaustive": 1 << 16,
        "one_site_actual_rank_quadruples": len(histogram),
        "every_tensor_checked_against_two_piece_price_and_flip_restrictions": True,
        "two_sites_F4_coefficient_masks_exhaustive": 4**4,
        "two_sites_use_literal_16_by_16_physical_cuts": True,
        "single_site_example_ranks_T_then_E_minus_T": list(one_example),
        "coupled_example_ranks_T_tensor_T_then_complement": list(two_example),
        "unrelated_pencils_at_m4_price_squared": 4*(4**2-1),
        "unrelated_pencils_at_m4_claimed_bound_squared": 4**3,
        "finite_controls_are_not_all_parameter_proofs": True,
    }


def main():
    result = {"bilinear_observations": run_bilinear_checks()}
    result["local_planes"] = run_plane_checks()
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
