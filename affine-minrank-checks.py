#!/usr/bin/env python3
"""Exact finite controls for the one-sided constructive affine MinRank theorem.

Standard library only. No network, third-party code, or output files.

The algorithm uses an explicit affine pencil M0 + sum(lambda_i Mi) over a
prime field or F4. It returns a BASE-FIELD point and a certificate k such that
    k <= rank M(lambda) over EVERY extension, and
    rank M(returned point) <= codim(final row space) <= (s+1)^2 k.
The universal statement follows from the certificate identities, not from
enumerating finite extension points. The checks separately verify every
inconsistency identity, all triangular cross-block zeros, and the final
annihilator. The optional original-lab comparison does not run its main suite.

The norm-shell controls construct literal Weyl/phase matrices and Bell
projectors over F4 for m=3 and m=9. At each size they check zero, constant-one,
and five seeded arbitrary phase profiles, including every entry of the two
complete physical cuts and the center/difference partial-transpose identity.
They do not assume radiality or replace a physical rank by a one-block rank.
For m=3 they also solve and normalize an actual order-four intertwiner and
check all 64 degree-below-three F4 polynomials against its radial symbols and
the repeated-root rank-gcd formula. No archived tensor is regenerated.

Examples:
    python3 affine-minrank-checks.py
    python3 affine-minrank-checks.py --show-certificates
    python3 affine-minrank-checks.py --compare-original-lab ../current_record/factoring_lab.py

These are bounded implementation checks, not an asymptotic proof, a factoring
algorithm, or a verification of the archived 480-tensor source.
"""

import argparse
import importlib.util
import itertools
import json
import random
import sys
from fractions import Fraction


class Field:
    """Small prime fields, or F4 = F2[a]/(a^2+a+1), encoded 0,1,a,1+a."""

    def __init__(self, order):
        if order != 4 and (order < 2 or any(order % d == 0
                for d in range(2, int(order ** 0.5) + 1))):
            raise ValueError("The order must be prime or four")
        self.order = order
        self.name = "F4" if order == 4 else "F%d" % order

    def add(self, a, b):
        return a ^ b if self.order == 4 else (a + b) % self.order

    def neg(self, a):
        return a if self.order == 4 else (-a) % self.order

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        if self.order != 4:
            return a * b % self.order
        answer = 0
        while b:
            if b & 1:
                answer ^= a
            b >>= 1
            a <<= 1
            if a & 4:
                a ^= 7
        return answer

    def inv(self, a):
        if not a:
            raise ZeroDivisionError("zero has no inverse")
        if self.order == 4:
            return self.mul(a, a)
        return pow(a, self.order - 2, self.order)

    def dot(self, x, y):
        value = 0
        for a, b in zip(x, y):
            value = self.add(value, self.mul(a, b))
        return value


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def rref(matrix, width, field):
    rows = [list(row) for row in matrix]
    if any(len(row) != width for row in rows):
        raise ValueError("matrix dimensions disagree")
    pivots = []
    for j in range(width):
        i = next((i for i in range(len(pivots), len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        pivot = len(pivots)
        rows[pivot], rows[i] = rows[i], rows[pivot]
        scale = field.inv(rows[pivot][j])
        rows[pivot] = [field.mul(scale, x) for x in rows[pivot]]
        for i, row in enumerate(rows):
            if i != pivot and row[j]:
                scale = row[j]
                rows[i] = [field.sub(x, field.mul(scale, y))
                           for x, y in zip(row, rows[pivot])]
        pivots.append(j)
        if len(pivots) == len(rows):
            break
    return rows[:len(pivots)], pivots


def rank(matrix, width, field):
    return len(rref(matrix, width, field)[1])


def nullspace(matrix, width, field):
    rows, pivots = rref(matrix, width, field)
    result = []
    for j in range(width):
        if j not in pivots:
            vector = [0] * width
            vector[j] = 1
            for row, pivot in zip(rows, pivots):
                vector[pivot] = field.neg(row[j])
            result.append(vector)
    return result


def left_multiply(left, right, width, field):
    result = []
    for weights in left:
        row = [0] * width
        for a, source in zip(weights, right):
            if a:
                row = [field.add(x, field.mul(a, y)) for x, y in zip(row, source)]
        result.append(row)
    return result


def affine_value(matrices, point, field):
    answer = [list(row) for row in matrices[0]]
    for a, matrix in zip(point, matrices[1:]):
        if a:
            answer = [[field.add(x, field.mul(a, y)) for x, y in zip(row, source)]
                      for row, source in zip(answer, matrix)]
    return answer


def entry(matrix, row_vector, column, field):
    return field.dot(row_vector, [row[column] for row in matrix])


def zero_entry_system(family, width, field):
    """Solve all entry equations, or return a <=s+1 equation identity 1=0.

    Each stored pivot involves only the selected independent original equations.
    A discarded consistent equation is never needed by a later certificate.
    Constants use the convention a.lambda + c = 0, including in odd fields.
    """
    s = len(family) - 1
    pivots, saved = {}, []
    for row in range(len(family[0])):
        for column in range(width):
            lhs = [matrix[row][column] for matrix in family[1:]]
            constant = family[0][row][column]
            combination = {len(saved): 1}
            for pivot in sorted(pivots):
                if not lhs[pivot]:
                    continue
                old_lhs, old_constant, old_combination = pivots[pivot]
                scale = lhs[pivot]
                lhs = [field.sub(x, field.mul(scale, y)) for x, y in zip(lhs, old_lhs)]
                constant = field.sub(constant, field.mul(scale, old_constant))
                for key, value in old_combination.items():
                    combination[key] = field.sub(combination.get(key, 0),
                                                 field.mul(scale, value))
                    if not combination[key]:
                        del combination[key]
            pivot = next((j for j, x in enumerate(lhs) if x), None)
            if pivot is not None:
                scale = field.inv(lhs[pivot])
                pivots[pivot] = ([field.mul(scale, x) for x in lhs],
                                 field.mul(scale, constant),
                                 {key: field.mul(scale, value)
                                  for key, value in combination.items()})
                saved.append((row, column))
            elif constant:
                choices = saved + [(row, column)]
                scale = field.inv(constant)
                circuit = [(choices[key][0], choices[key][1], field.mul(scale, value))
                           for key, value in sorted(combination.items())]
                assert len(circuit) <= s + 1
                return None, circuit
    point = [0] * s
    for pivot in sorted(pivots, reverse=True):
        lhs, constant, _ = pivots[pivot]
        point[pivot] = field.neg(field.add(constant, field.dot(lhs, point)))
    return point, []


def one_sided_affine_minrank(matrices, width, field):
    """Return the complete original-coordinate certificate and a base-field point."""
    if not matrices or width < 0:
        raise ValueError("Need an offset matrix and a nonnegative width")
    p, s = len(matrices[0]), len(matrices) - 1
    if any(len(matrix) != p or any(len(row) != width or
            any(not isinstance(x, int) or not 0 <= x < field.order for x in row)
            for row in matrix) for matrix in matrices):
        raise ValueError("affine matrix dimensions or field entries disagree")
    rows, family, stages = eye(p), [[list(row) for row in m] for m in matrices], []
    while True:
        point, circuit = zero_entry_system(family, width, field)
        if point is not None:
            actual = affine_value(matrices, point, field)
            return {"field": field.name, "p": p, "q": width, "s": s,
                    "parameter": point, "k": len(stages),
                    "rank": rank(actual, width, field), "upper": p - len(rows),
                    "stages": stages, "final_row_space": rows}
        stage = {"entries": [{"row": list(rows[i]), "column": j, "weight": a}
                             for i, j, a in circuit], "dimension_before": len(rows)}
        columns = sorted({j for _, j, _ in circuit})
        constraints = [[row[j] for row in matrix] for matrix in family for j in columns]
        kernel = nullspace(constraints, len(rows), field)
        stage["dimension_after"] = len(kernel)
        assert 1 <= len(rows) - len(kernel) <= (s + 1) ** 2
        rows = left_multiply(kernel, rows, p, field)
        family = [left_multiply(kernel, matrix, width, field) for matrix in family]
        stages.append(stage)


def audit_certificate(matrices, width, field, certificate):
    p, n = len(matrices[0]), len(matrices)
    stages, final_rows = certificate["stages"], certificate["final_row_space"]
    assert certificate["k"] == len(stages)
    actual = affine_value(matrices, certificate["parameter"], field)
    cross_zeros, identities = 0, []
    for i, stage in enumerate(stages):
        tests = stage["entries"]
        assert 1 <= len(tests) <= n
        identity = [0] * n
        for test in tests:
            assert len(test["row"]) == p and 0 <= test["column"] < width
            for j, matrix in enumerate(matrices):
                identity[j] = field.add(identity[j], field.mul(test["weight"],
                    entry(matrix, test["row"], test["column"], field)))
        assert identity == [1] + [0] * (n - 1)
        identities.append(identity)
        for earlier in stages[:i]:
            for new in tests:
                for old in earlier["entries"]:
                    for matrix in matrices:
                        assert entry(matrix, new["row"], old["column"], field) == 0
                        cross_zeros += 1
    assert rank(final_rows, p, field) == len(final_rows)
    assert all(not x for row in left_multiply(final_rows, actual, width, field) for x in row)
    upper = p - len(final_rows)
    actual_rank = rank(actual, width, field)
    assert certificate["rank"] == actual_rank <= upper == certificate["upper"]
    assert upper <= n * n * len(stages)
    return {"inconsistency_identities": identities, "triangular_cross_zeros": cross_zeros,
            "returned_rank": actual_rank, "certified_lower": len(stages), "upper": upper}


def enumerate_ranks(matrices, width, field, certificate=None):
    ranks = []
    for point in itertools.product(range(field.order), repeat=len(matrices) - 1):
        matrix = affine_value(matrices, point, field)
        value = rank(matrix, width, field)
        ranks.append(value)
        if certificate is not None:
            chosen = []
            for stage in certificate["stages"]:
                test = next(test for test in stage["entries"]
                            if entry(matrix, test["row"], test["column"], field))
                chosen.append(test)
            triangular = [[entry(matrix, row["row"], col["column"], field)
                           for col in chosen] for row in chosen]
            assert all(triangular[i][i] for i in range(len(chosen)))
            assert all(not triangular[i][j] for i in range(len(chosen)) for j in range(i))
            assert rank(triangular, len(chosen), field) == len(chosen) <= value
    return min(ranks), ranks


def check_instance(matrices, width, field, extension=False):
    certificate = one_sided_affine_minrank(matrices, width, field)
    audit = audit_certificate(matrices, width, field, certificate)
    optimum, _ = enumerate_ranks(matrices, width, field, certificate)
    assert certificate["k"] <= optimum <= certificate["rank"]
    if extension:
        assert field.order == 2
        extension_optimum, _ = enumerate_ranks(matrices, width, Field(4), certificate)
        assert certificate["k"] <= extension_optimum <= optimum
        assert certificate["rank"] <= len(matrices) ** 2 * extension_optimum
    return certificate, audit


def check_edge_cases():
    count = 0
    for order in (2, 3, 5, 4):
        field = Field(order)
        for p, q in ((0, 0), (0, 3), (3, 0)):
            matrices = [[[0] * q for _ in range(p)] for _ in range(3)]
            certificate, _ = check_instance(matrices, q, field)
            assert certificate["k"] == certificate["rank"] == 0
            count += 1
        for matrices in ([eye(3)], [eye(3), eye(3)],
                         [[[0, 0], [0, 0]], eye(2)],
                         [eye(3), [[1, 0, 0], [0, 0, 0], [0, 0, 1]],
                          [[1, 0, 0], [0, 0, 0], [0, 0, 1]], [[0] * 3 for _ in range(3)]]):
            width = len(matrices[0][0])
            certificate, _ = check_instance(matrices, width, field)
            if len(matrices) == 1:
                assert certificate["k"] == certificate["rank"] == 3
            count += 1
    return count


def check_binary_lines():
    field, count = Field(2), 0
    matrices = [[[a & 1, (a >> 1) & 1], [(a >> 2) & 1, (a >> 3) & 1]]
                for a in range(16)]
    for offset, direction in itertools.product(matrices, repeat=2):
        check_instance([offset, direction], 2, field, extension=True)
        count += 1
    return count


def check_other_fields():
    generator, count = random.Random(304), 0
    for order in (3, 5, 4):
        field = Field(order)
        # This inconsistent pair needs a signed combination in odd characteristic.
        check_instance([[[0, 0], [0, field.neg(1)]], eye(2)], 2, field)
        count += 1
        for trial in range(24):
            p, q, s = 1 + trial % 4, 1 + (trial // 4) % 4, trial % 3
            matrices = [[[generator.randrange(order) for _ in range(q)] for _ in range(p)]
                        for _ in range(s + 1)]
            check_instance(matrices, q, field)
            count += 1
    return count


def literal_witnesses():
    f2, f4 = Field(2), Field(4)
    # Literal pencil [[1,lambda],[lambda,lambda+1]] has extension minimum one.
    gap = [[[1, 0], [0, 1]], [[0, 1], [1, 1]]]
    certificate, audit = check_instance(gap, 2, f2, extension=True)
    base_min, binary_ranks = enumerate_ranks(gap, 2, f2)
    extension_min, extension_ranks = enumerate_ranks(gap, 2, f4, certificate)
    assert binary_ranks == [2, 2] and extension_ranks == [2, 2, 1, 1]
    # The existential projection ell(1)=1, ell(a)=0 returns the base-field matrix.
    extension_matrix = affine_value(gap, [2], f4)
    projected = [[value & 1 for value in row] for row in extension_matrix]
    assert projected == gap[0] and rank(projected, 2, f2) == 2 * extension_min
    gap_result = {"pencil": gap, "binary_ranks": binary_ranks,
                  "F4_ranks_at_0_1_a_1plus_a": extension_ranks,
                  "certificate": certificate, "audit": audit}
    # The lower-certificate matrix is triangular, but is not diagonal.
    triangular = [[[1, 1], [0, 1]]]
    tri_certificate, tri_audit = check_instance(triangular, 2, f2)
    assert tri_certificate["k"] == 2
    assert tri_audit["triangular_cross_zeros"] == 1
    first, second = [stage["entries"][0] for stage in tri_certificate["stages"]]
    assert entry(triangular[0], first["row"], second["column"], f2) == 1
    result = {"extension_gap": gap_result,
              "upper_triangular": {"pencil": triangular, "certificate": tri_certificate,
                                   "audit": tri_audit}}
    for order in (3, 4):
        field = Field(order)
        pencil = [[[0, 0], [0, 2]], eye(2)]
        cert, cert_audit = check_instance(pencil, 2, field)
        assert len(cert["stages"][0]["entries"]) == 2
        result["nontrivial_" + field.name + "_circuit"] = {
            "pencil": pencil, "certificate": cert, "audit": cert_audit}
    # The assembled manuscript's parameter-dependent triangular example.
    triangular_pencil = [eye(3), [[0, 1, 0], [0, 0, 1], [0, 0, 0]]]
    for order in (2, 3, 4, 5):
        field = Field(order)
        cert, cert_audit = check_instance(triangular_pencil, 3, field)
        assert cert["k"] == cert["rank"] == 3
        assert [stage["entries"][0]["row"] for stage in cert["stages"]] == eye(3)
        assert [stage["entries"][0]["column"] for stage in cert["stages"]] == [0, 1, 2]
        assert [stage["dimension_after"] for stage in cert["stages"]] == [2, 1, 0]
        if order == 2:
            result["manuscript_triangular_pencil"] = {
                "pencil": triangular_pencil, "certificate": cert, "audit": cert_audit}
        # diag(lambda1, lambda2, 1-lambda1-lambda2): all three diagonal
        # equations are needed and their weights are literally one.
        last = field.neg(1)
        circuit_pencil = [[[0, 0, 0], [0, 0, 0], [0, 0, 1]],
                         [[1, 0, 0], [0, 0, 0], [0, 0, last]],
                         [[0, 0, 0], [0, 1, 0], [0, 0, last]]]
        cert, _ = check_instance(circuit_pencil, 3, field)
        assert cert["k"] == cert["rank"] == 1
        assert len(cert["stages"][0]["entries"]) == 3
        assert [test["weight"] for test in cert["stages"][0]["entries"]] == [1, 1, 1]
        # The literal zero-feasible family (lambda-1)B from the manuscript.
        b = [[1, 0, 1], [0, 1, 1]]
        cert, _ = check_instance([[[field.neg(x) for x in row] for row in b], b], 3, field)
        assert cert["k"] == cert["rank"] == 0 and cert["parameter"] == [1]
    return result


def check_nonzero_space_charts():
    """Exact small controls of the manuscript's new nonzero-space corollary."""
    field = Field(2)
    fixtures = [[eye(2)], [eye(2), [[0, 1], [1, 1]]],
                [[[1, 0], [0, 0]], [[0, 0], [0, 1]]]]
    results = []
    for basis in fixtures:
        d, width = len(basis), 2
        assert rank([[x for row in matrix for x in row] for matrix in basis], 4, field) == d
        charts = []
        for i in range(d):
            pencil = [basis[i]] + [matrix for j, matrix in enumerate(basis) if j != i]
            certificate, _ = check_instance(pencil, width, field, extension=True)
            assert certificate["k"] >= 1
            charts.append(certificate)
        k = min(chart["k"] for chart in charts)
        returned_rank = min(chart["rank"] for chart in charts)
        minima = {}
        for order in (2, 4):
            extension = Field(order)
            ranks = [rank(affine_value([[[0, 0], [0, 0]]] + basis, point, extension), 2, extension)
                     for point in itertools.product(range(order), repeat=d) if any(point)]
            minima[extension.name] = min(ranks)
            assert 1 <= k <= min(ranks) <= returned_rank <= d * d * k
        results.append({"basis": basis, "d": d, "chart_lower_bounds": [c["k"] for c in charts],
                        "k": k, "returned_rank": returned_rank, "nonzero_minima": minima})
    assert results[1]["nonzero_minima"] == {"F2": 2, "F4": 1}
    return results


def tensor_cuts_from_table(table):
    """Literal two-label XOR tensors; complete 4 by 4 physical flattenings."""
    row, column = [[0] * 4 for _ in range(4)], [[0] * 4 for _ in range(4)]
    for x, u, b, y in itertools.product(range(2), repeat=4):
        value = table[x ^ y][x ^ u] if x ^ u ^ b ^ y == 0 else 0
        row[2 * x + y][2 * b + u] = value
        column[2 * x + u][2 * b + y] = value
    return row, column


def block_diagonal(blocks):
    order = sum(len(block) for block in blocks)
    answer = [[0] * order for _ in range(order)]
    offset = 0
    for block in blocks:
        for i, row in enumerate(block):
            answer[offset + i][offset:offset + len(block)] = row
        offset += len(block)
    return answer


def check_complete_weighted_stacks():
    field = Field(2)
    # f1=1+g, f2=z, and f1+f2=the unit-crossing table [g=z].
    row1, col1 = tensor_cuts_from_table([[1, 1], [0, 0]])
    row2, col2 = tensor_cuts_from_table([[0, 1], [0, 1]])
    unit_row, unit_col = tensor_cuts_from_table([[1, 0], [0, 1]])
    zero = [[0] * 4 for _ in range(4)]
    assert rank(unit_row, 4, field) == rank(unit_col, 4, field) == 4
    assert (rank(row1, 4, field), rank(col1, 4, field)) == (1, 4)
    assert (rank(row2, 4, field), rank(col2, 4, field)) == (4, 1)
    result = []
    for j in (-1, 0, 1):
        t = Fraction(2 ** j) if j >= 0 else Fraction(1, 2 ** (-j))
        a, b = (1, 4 ** j) if j >= 0 else (4 ** (-j), 1)
        root_ab = 2 ** abs(j)
        pencil = [block_diagonal([zero] * a + [unit_col] * b),
                  block_diagonal([row1] * a + [col1] * b),
                  block_diagonal([row2] * a + [col2] * b)]
        width = 4 * (a + b)
        certificate, _ = check_instance(pencil, width, field)
        for point in itertools.product(range(2), repeat=2):
            actual_row = affine_value([zero, row1, row2], point, field)
            actual_complement = affine_value([unit_col, col1, col2], point, field)
            weighted_sum = Fraction(rank(actual_row, 4, field), 1) / t
            weighted_sum += t * rank(actual_complement, 4, field)
            actual_stack = affine_value(pencil, point, field)
            assert Fraction(rank(actual_stack, width, field), root_ab) == weighted_sum
        result.append({"j": j, "a": a, "b": b, "stack_order": width,
                       "parameter": certificate["parameter"], "k": certificate["k"],
                       "rank": certificate["rank"]})
    # The exact dyadic kernel sum for a dyadic aspect is three (finite tails <3).
    assert sum((min(Fraction(1, 2 ** j), Fraction(2 ** j)) if j >= 0 else
                min(Fraction(2 ** (-j)), Fraction(1, 2 ** (-j))))
               for j in range(-20, 21)) < 3
    return {"literal_cuts": {"R_f1": row1, "C_f1": col1,
                              "R_f2": row2, "C_f2": col2}, "stacks": result}


def polynomial_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def polynomial_remainder(a, b, field):
    a, b = polynomial_trim(a), polynomial_trim(b)
    if not b:
        raise ZeroDivisionError("zero polynomial divisor")
    while len(a) >= len(b):
        shift = len(a) - len(b)
        scale = field.mul(a[-1], field.inv(b[-1]))
        for j, value in enumerate(b):
            a[shift + j] = field.sub(a[shift + j], field.mul(scale, value))
        a = polynomial_trim(a)
    return a


def polynomial_gcd(a, b, field):
    a, b = polynomial_trim(a), polynomial_trim(b)
    while b:
        a, b = b, polynomial_remainder(a, b, field)
    return [field.mul(field.inv(a[-1]), x) for x in a] if a else []


def polynomial_matrix(p, matrix, field):
    size = len(matrix)
    answer, power = [[0] * size for _ in range(size)], eye(size)
    for coefficient in p:
        answer = [[field.add(a, field.mul(coefficient, b)) for a, b in zip(row, source)]
                  for row, source in zip(answer, power)]
        power = left_multiply(power, matrix, size, field)
    return answer


def check_repeated_root_gcd():
    field = Field(4)
    h = [1, 1, 1, 1]  # (X+1)^3, with multiplicity three, not just one root.
    z = [[0, 0, 1], [1, 0, 1], [0, 1, 1]]
    assert polynomial_matrix([0, 0, 0, 0, 1], z, field) == eye(3)
    polynomials, expected = ([1], [1, 1], [1, 0, 1], h), (3, 2, 1, 0)
    results = []
    for p, wanted in zip(polynomials, expected):
        actual = polynomial_matrix(p, z, field)
        degree_gcd = len(polynomial_gcd(p, h, field)) - 1
        assert rank(actual, 3, field) == wanted == 3 - degree_gcd
        results.append({"polynomial_low_first": p, "matrix": actual,
                        "rank": wanted, "gcd_degree": degree_gcd})
    return {"Z": z, "h": h, "controls": results}


def ternary_add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def ternary_scale(a, x):
    return tuple(a * value % 3 for value in x)


def phase_space_matrices(b):
    """Literal D(u,v) and T(u,v)=D(u,v)T0 in the manuscript's conventions.

    Positions/exponents lie in F3^b; coefficients lie in F4, with omega=2.
    The coefficient-field image of the odd integer m=3^b is one.
    """
    points = list(itertools.product(range(3), repeat=b))
    index = {point: i for i, point in enumerate(points)}
    size, omega_powers = len(points), (1, 2, 3)
    displacements, phases = {}, {}
    for u, v in itertools.product(points, repeat=2):
        displacement = [[0] * size for _ in range(size)]
        phase = [[0] * size for _ in range(size)]
        half_u = ternary_scale(2, u)
        for j, x in enumerate(points):
            shifted = ternary_add(x, u)
            centered = ternary_add(x, half_u)
            exponent = sum(a * value for a, value in zip(v, centered)) % 3
            displacement[index[shifted]][j] = omega_powers[exponent]
            reflected = ternary_scale(2, x)
            output = ternary_add(u, reflected)
            centered = ternary_add(reflected, half_u)
            exponent = sum(a * value for a, value in zip(v, centered)) % 3
            phase[index[output]][j] = omega_powers[exponent]
        displacements[u, v], phases[u, v] = displacement, phase
    return points, index, displacements, phases


def trace_product(left, right, field):
    value = 0
    for i, row in enumerate(left):
        for j, coefficient in enumerate(row):
            if coefficient and right[j][i]:
                value = field.add(value, field.mul(coefficient, right[j][i]))
    return value


def matrix_from_phase_profile(profile, phases, size, field):
    answer = [[0] * size for _ in range(size)]
    for key, coefficient in profile.items():
        if coefficient:
            for i, row in enumerate(phases[key]):
                for j, value in enumerate(row):
                    if value:
                        answer[i][j] = field.add(answer[i][j], field.mul(coefficient, value))
    return answer


def check_literal_bell_cuts():
    """Check full 9x9 and 81x81 cuts, without invoking a rank-gcd surrogate.

    For A_R=sum_(a,k) (1-W(a,2k)) Pi_(a,k), the literal tensor dictionary is
        A(x,u;b,y) = (A_R)[(x,y),(b,u)].
    Construct the second complete flattening from these four indices and
    check (I-A_R)^Gamma = direct_sum_(c in G) R after the stated permutation.
    Every matrix equality and both Gaussian-elimination ranks are checked.
    """
    field, results = Field(4), []
    omega_powers = (1, 2, 3)
    for b in (1, 2):
        points, index, _, phases = phase_space_matrices(b)
        size, keys = len(points), list(phases)
        order = size * size
        identity = eye(size)
        for key in keys:
            assert trace_product(identity, phases[key], field) == 1
            for other in keys:
                assert trace_product(phases[key], phases[other], field) == int(key == other)
        assert matrix_from_phase_profile(dict.fromkeys(keys, 1), phases, size, field) == identity

        # Each list stores the nonzero coordinates of a literal Bell vector
        # and its dual. No conjugation or characteristic-zero normalization
        # is implicit: the dual phase has the negative ternary exponent.
        bell_pairs = {}
        for a, k in keys:
            vector, dual = {}, {}
            for x in points:
                coordinate = size * index[ternary_add(x, a)] + index[x]
                exponent = sum(v * value for v, value in zip(k, x)) % 3
                vector[coordinate] = omega_powers[exponent]
                dual[coordinate] = omega_powers[-exponent % 3]
            bell_pairs[a, k] = vector, dual
        for key, (_, dual) in bell_pairs.items():
            for other, (vector, _) in bell_pairs.items():
                pairing = 0
                for coordinate, value in dual.items():
                    pairing = field.add(pairing, field.mul(value, vector.get(coordinate, 0)))
                assert pairing == int(key == other)

        seed = 386 + size
        generator = random.Random(seed)
        profiles = [("zero", dict.fromkeys(keys, 0)),
                    ("one", dict.fromkeys(keys, 1))]
        profiles.extend(("seeded_%d" % trial,
                         {key: generator.randrange(4) for key in keys}) for trial in range(5))
        profile_results = []
        for name, profile in profiles:
            matrix = matrix_from_phase_profile(profile, phases, size, field)
            assert all(trace_product(matrix, phases[key], field) == value
                       for key, value in profile.items())
            physical_row = [[0] * order for _ in range(order)]
            for (a, k), (vector, dual) in bell_pairs.items():
                coefficient = field.sub(1, profile[a, ternary_scale(2, k)])
                for i, x in vector.items():
                    for j, y in dual.items():
                        physical_row[i][j] = field.add(physical_row[i][j],
                            field.mul(coefficient, field.mul(x, y)))

            physical_complement_column = [[0] * order for _ in range(order)]
            for x, u, column_b, y in itertools.product(range(size), repeat=4):
                tensor_value = physical_row[size * x + y][size * column_b + u]
                crossing_value = int(x == column_b and u == y)
                physical_complement_column[size * x + u][size * column_b + y] = (
                    field.sub(crossing_value, tensor_value))

            # Inverse of (r,s) -> ((r+s)/2,(r-s)/2) in the label field F3.
            centers = [[size * index[ternary_add(c, t)] +
                        index[ternary_add(c, ternary_scale(2, t))] for t in points]
                       for c in points]
            for c, d, i, j in itertools.product(range(size), repeat=4):
                actual = physical_complement_column[centers[c][i]][centers[d][j]]
                assert actual == (matrix[i][j] if c == d else 0)
            defect = sum(value != 1 for value in profile.values())
            matrix_rank = rank(matrix, size, field)
            row_rank = rank(physical_row, order, field)
            column_rank = rank(physical_complement_column, order, field)
            assert row_rank == defect
            assert column_rank == size * matrix_rank
            profile_results.append({"profile": name, "B": defect, "rank_R": matrix_rank,
                                    "complete_R_A": row_rank,
                                    "complete_C_E_minus_A": column_rank})
        results.append({"m": size, "full_matrix_order": order, "seed": seed,
                        "phase_trace_pairings": order * order,
                        "Bell_dual_pairings": order * order,
                        "profiles": profile_results,
                        "entrywise_partial_transpose_checks": len(profiles) * order * order})
    return results


def check_literal_norm_circle_intertwiner():
    """The actual m=3 norm-circle action, not just a chosen companion matrix.

    In F9=F3[i]/(i^2+1), multiplication by i sends (u,v) to (-v,u).
    Solve Z D(z)=D(iz) Z for the two symplectic generators, normalize Z^4=I,
    and check the phase action and all 4^3 reduced polynomial symbols.
    """
    field = Field(4)
    points, _, displacements, phases = phase_space_matrices(1)
    size, constraints = len(points), []

    def action(key):
        u, v = key
        return ternary_scale(2, v), u

    for key in (((1,), (0,)), ((0,), (1,))):
        source, target = displacements[key], displacements[action(key)]
        for i, j in itertools.product(range(size), repeat=2):
            equation = [0] * (size * size)
            for k in range(size):
                equation[size * i + k] = field.add(equation[size * i + k], source[k][j])
                equation[size * k + j] = field.sub(equation[size * k + j], target[i][k])
            constraints.append(equation)
    solutions = nullspace(constraints, size * size, field)
    assert len(solutions) == 1
    z = [solutions[0][size * i:size * (i + 1)] for i in range(size)]
    assert rank(z, size, field) == size
    fourth = polynomial_matrix([0, 0, 0, 0, 1], z, field)
    scalar = fourth[0][0]
    assert scalar and fourth == [[scalar * int(i == j) for j in range(size)] for i in range(size)]
    # On F4*, c^4=c, so this is the unique scalar normalization.
    z = [[field.mul(field.inv(scalar), value) for value in row] for row in z]
    assert polynomial_matrix([0, 0, 0, 0, 1], z, field) == eye(size)
    for key in phases:
        assert left_multiply(z, displacements[key], size, field) == (
            left_multiply(displacements[action(key)], z, size, field))
        assert left_multiply(z, phases[key], size, field) == (
            left_multiply(phases[action(key)], z, size, field))

    h = [1, 1, 1, 1]
    assert not any(value for row in polynomial_matrix(h, z, field) for value in row)
    powers = [polynomial_matrix([0] * j + [1], z, field) for j in range(size)]
    assert rank([[x for row in matrix for x in row] for matrix in powers], size * size, field) == size
    rank_counts, symbol_tuples = {}, set()
    for polynomial in itertools.product(range(4), repeat=size):
        matrix = polynomial_matrix(polynomial, z, field)
        profile = {key: trace_product(matrix, phase, field) for key, phase in phases.items()}
        assert all(profile[key] == profile[action(key)] for key in phases)
        # The shells are the origin and the two nonzero norms u^2+v^2.
        shell_values = {}
        for (u, v), value in profile.items():
            shell = None if (u, v) == ((0,), (0,)) else (u[0] ** 2 + v[0] ** 2) % 3
            assert shell not in shell_values or shell_values[shell] == value
            shell_values[shell] = value
        symbol_tuples.add(tuple(profile[key] for key in phases))
        assert matrix_from_phase_profile(profile, phases, size, field) == matrix
        actual_rank = rank(matrix, size, field)
        degree_gcd = len(polynomial_gcd(polynomial, h, field)) - 1
        assert actual_rank == size - degree_gcd
        rank_counts[actual_rank] = rank_counts.get(actual_rank, 0) + 1
    assert len(symbol_tuples) == 4 ** size
    controls = []
    for polynomial, expected in zip(([1], [1, 1], [1, 0, 1], h), (3, 2, 1, 0)):
        assert rank(polynomial_matrix(polynomial, z, field), size, field) == expected
        controls.append({"polynomial_low_first": polynomial, "rank": expected})
    return {"m": size, "norm_circle_action": "(u,v) -> (-v,u) over F3",
            "intertwiner_solution_dimension": len(solutions), "normalized_Z": z,
            "minimal_polynomial_low_first": h, "polynomials_checked": 4 ** size,
            "distinct_radial_symbols": len(symbol_tuples), "rank_counts": rank_counts,
            "repeated_root_controls": controls}


def compare_original_lab(path):
    """Import only the supplied local lab; no execution of its __main__ suite."""
    specification = importlib.util.spec_from_file_location("provided_factoring_lab", path)
    module = importlib.util.module_from_spec(specification)
    old_bytecode_setting = sys.dont_write_bytecode
    try:
        sys.dont_write_bytecode = True
        specification.loader.exec_module(module)
    finally:
        sys.dont_write_bytecode = old_bytecode_setting
    field = Field(2)
    fixtures = [([[1, 2], [2, 3]], 2), ([[3, 2]], 2),
                ([[1, 2, 4], [1, 0, 4], [1, 0, 4], [0, 0, 0]], 3),
                ([[0, 0], [1, 2]], 2), ([[]], 3), ([[0, 0]], 0)]
    result = []
    for bit_matrices, width in fixtures:
        matrices = [[[int(row >> j & 1) for j in range(width)] for row in matrix]
                    for matrix in bit_matrices]
        certificate, _ = check_instance(matrices, width, field)
        mask, k, upper, blocks = module.bounded_affine_binary_rank(bit_matrices, width)
        point = [int(mask >> j & 1) for j in range(len(matrices) - 1)]
        returned_rank = rank(affine_value(matrices, point, field), width, field)
        optimum, _ = enumerate_ranks(matrices, width, field)
        assert k <= optimum <= returned_rank <= upper <= 2 * len(matrices) ** 2 * k
        for point in itertools.product(range(4), repeat=len(matrices) - 1):
            matrix = affine_value(matrices, point, Field(4))
            assert k <= rank(matrix, width, Field(4))
            for block in blocks:
                assert any(
                    Field(4).dot([int(a >> i & 1) for i in range(len(matrix))],
                        [Field(4).dot(row, [int(b >> j & 1) for j in range(width)])
                         for row in matrix]) for a, b in block)
        for i, block in enumerate(blocks):
            for earlier in blocks[:i]:
                for a, b in block:
                    for c, d in earlier:
                        for matrix in matrices:
                            av, cv = ([int(v >> j & 1) for j in range(len(matrix))]
                                      for v in (a, c))
                            bv, dv = ([int(v >> j & 1) for j in range(width)] for v in (b, d))
                            assert field.dot(av, [field.dot(row, dv) for row in matrix]) == 0
                            assert field.dot(cv, [field.dot(row, bv) for row in matrix]) == 0
        result.append({"shape": [len(matrices[0]), width], "s": len(matrices) - 1,
                       "one_sided": [certificate["k"], certificate["rank"], certificate["upper"]],
                       "original_two_sided": [k, returned_rank, upper]})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show-certificates", action="store_true")
    parser.add_argument("--compare-original-lab", metavar="PATH")
    args = parser.parse_args()
    counts = {"edge_and_repeated_parameter_cases": check_edge_cases(),
              "all_binary_2x2_affine_lines_with_F4_points": check_binary_lines(),
              "F3_F5_F4_directed_and_seeded_cases": check_other_fields()}
    witnesses = literal_witnesses()
    charts = check_nonzero_space_charts()
    stacks = check_complete_weighted_stacks()
    cyclic = check_repeated_root_gcd()
    bell_cuts = check_literal_bell_cuts()
    norm_circle = check_literal_norm_circle_intertwiner()
    print(json.dumps({"finite_checks_passed": counts,
        "literal_extension_gap": {k: v for k, v in witnesses["extension_gap"].items()
                                  if k != "certificate"},
        "literal_triangular_certificate": witnesses["upper_triangular"],
        "nontrivial_circuit_checks": {name: {"pencil": value["pencil"],
            "weights": [entry["weight"] for entry in value["certificate"]["stages"][0]["entries"]],
            "audit": value["audit"]} for name, value in witnesses.items()
            if name.startswith("nontrivial_")},
        "complete_weighted_stack_checks": stacks["stacks"],
        "nonzero_space_chart_checks": charts,
        "repeated_root_gcd_ranks": [x["rank"] for x in cyclic["controls"]],
        "literal_Bell_physical_cut_checks": bell_cuts,
        "literal_m3_norm_circle_intertwiner": norm_circle}, indent=2))
    if args.compare_original_lab:
        print("Original supplied binary two-sided lab comparison:")
        print(json.dumps(compare_original_lab(args.compare_original_lab), indent=2))
    if args.show_certificates:
        print("Full literal certificates, complete physical cuts, and cyclic controls:")
        print(json.dumps({"witnesses": witnesses, "weighted_stacks": stacks,
                          "cyclic_repeated_root": cyclic, "Bell_physical_cuts": bell_cuts,
                          "norm_circle_intertwiner": norm_circle}, indent=2))
    print("All exact controls passed. Universal extension validity uses the displayed proof identities.")


if __name__ == "__main__":
    main()
