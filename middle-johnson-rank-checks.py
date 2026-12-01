"""Exact binary checks for the combined middle-Johnson statements.

Standard library only. Run with Python 3.10 or later.
The m <= 6 comparisons and the m = 7 shifted pair build literal full subset
matrices. The m = 15
ambient values use the proved simultaneous decomposition and integer
multiplicities; they do not claim elimination on a 155,117,520-square matrix.
Finite checks test the formula implementation, not the all-parameter proof.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb


def binary_basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            j = v.bit_length() - 1
            if j in pivots:
                v ^= pivots[j]
            else:
                pivots[j] = v
                break
    return tuple(pivots.values())


def rank(vectors):
    return len(binary_basis(vectors))


def submasks(h):
    return tuple(d for d in range(h + 1) if not (d & ~h))


def multiplication_columns(h, terms):
    """Square-zero multiplication; terms must be distinct submasks of h."""
    masks = submasks(h)
    index = {d: i for i, d in enumerate(masks)}
    terms = tuple(terms)
    assert len(set(terms)) == len(terms)
    assert all(d in index for d in terms)
    return tuple(
        sum(1 << index[d | q] for d in terms if not (d & q))
        for q in masks
    )


@lru_cache(None)
def profiles(n):
    if n <= 2:
        return ((() if n == 0 else (n,), 1),)
    a = 1 if n % 2 else 2
    j = (n - a) // 2
    result = defaultdict(int)
    for v in range(j + 1):
        branch = comb(j, v) * (1 << (j - v))
        for tail, weight in profiles(v):
            result[(a,) + tail] += branch * weight
    return tuple(sorted(result.items()))


def multiplicities(m):
    result = defaultdict(int)
    for profile, weight in profiles(2 * m):
        h = sum(
            1 << q
            for q in range(len(profile))
            if q == len(profile) - 1 or profile[q + 1] == 2
        )
        result[h] += weight
    result = dict(sorted(result.items()))
    assert sum(weight * (1 << h.bit_count()) for h, weight in result.items()) == comb(2 * m, m)
    return result


def two_monomial_rank(h, a, b):
    """Unavailable masks mean zero; coincident monomials cancel."""
    s = h.bit_count()
    valid_a = a >= 0 and not (a & ~h)
    valid_b = b >= 0 and not (b & ~h)
    if a == b:
        return 0
    if not valid_a:
        return (1 << (s - b.bit_count())) if valid_b else 0
    if not valid_b:
        return 1 << (s - a.bit_count())
    if (a & b) == a:
        return 1 << (s - a.bit_count())
    if (a & b) == b:
        return 1 << (s - b.bit_count())
    return (
        (1 << (s - a.bit_count()))
        + (1 << (s - b.bit_count()))
        - (1 << (s - (a | b).bit_count() + 1))
    )


def operations(h, first_terms, second_terms):
    first = multiplication_columns(h, first_terms)
    second = multiplication_columns(h, second_terms)
    ra, rb = rank(first), rank(second)
    joint = rank(first + second)
    # Apply the first multiplication to each column of the second.
    product = []
    for column in second:
        image = 0
        while column:
            bit = column & -column
            image ^= first[bit.bit_length() - 1]
            column ^= bit
        product.append(image)
    return (ra, rb, rank(a ^ b for a, b in zip(first, second)),
            joint, ra + rb - joint, rank(product))


def ambient_operations(m, first_terms, second_terms):
    result = [0] * 6
    for h, mu in multiplicities(m).items():
        first = tuple(d for d in first_terms if not (d & ~h))
        second = tuple(d for d in second_terms if not (d & ~h))
        for i, value in enumerate(operations(h, first, second)):
            result[i] += mu * value
    return tuple(result)


def literal_checks():
    count = 0
    for m in range(7):
        words = tuple(sum(1 << q for q in c)
                      for c in combinations(range(2 * m), m))
        matrices = {
            e: tuple(sum((comb((x & y).bit_count(), e) & 1) << j
                         for j, y in enumerate(words)) for x in words)
            for e in range(m + 1)
        }
        mu = multiplicities(m)
        for e in range(m + 1):
            for f in range(e, m + 1):
                direct = rank(a ^ b for a, b in zip(matrices[e], matrices[f]))
                formula = sum(w * two_monomial_rank(h, m - e, m - f)
                              for h, w in mu.items())
                assert direct == formula, (m, e, f, direct, formula)
                count += 1
    return count


def shifted_pair_literal_check():
    """The common-coordinate obstruction, checked on all 3,432 subsets."""
    words = tuple(sum(1 << i for i in c) for c in combinations(range(14), 7))
    first, second = [], []
    for x in words:
        row_a = row_b = 0
        for j, y in enumerate(words):
            t = (x & y).bit_count()
            row_a |= int(3 <= t <= 6) << j  # binom(t+1,4) modulo 2
            row_b |= int(t in (3, 7)) << j  # binom(t,3) modulo 2
        first.append(row_a)
        second.append(row_b)
    ra, rb = rank(first), rank(second)
    joint = rank(first + second)
    products = []
    for row in second:
        out = 0
        while row:
            bit = row & -row
            out ^= first[bit.bit_length() - 1]
            row ^= bit
        products.append(out)
    values = (ra, rb, rank(a ^ b for a, b in zip(first, second)),
              joint, ra + rb - joint, rank(products))
    assert values == (728, 364, 366, 729, 363, 1)
    assert values == ambient_operations(7, (3, 4), (4,))
    return values


def character_multiplicities(m):
    """Independent descending subtraction of full formal weight characters."""
    remainder = {j: comb(2*m, m+j) for j in range(-m, m+1)}
    result = {}
    for h in range(m, 0, -1):
        mu = remainder[h]
        assert mu >= 0
        result[h] = mu
        counts = []
        start = 0
        for q in range(h.bit_length()):
            if (h >> q) & 1:
                counts += [2] + [1] * (q-start)
                start = q+1
        polynomial = {0: 1}
        for q, count in enumerate(counts):
            for _ in range(count):
                new = defaultdict(int)
                for exponent, coefficient in polynomial.items():
                    new[exponent] += coefficient
                    new[exponent+(1 << q)] += coefficient
                polynomial = new
        for exponent, coefficient in polynomial.items():
            remainder[exponent-h] -= mu * coefficient
    assert all(v == 0 for v in remainder.values())
    return {h: mu for h, mu in result.items() if mu}


def arbitrary_table_checks():
    """Every table through m=5: literal intersections versus Pascal/block action."""
    count = 0
    for m in range(6):
        words = tuple(sum(1 << q for q in s)
                      for s in combinations(range(2*m), m))
        intersections = tuple(tuple((x & y).bit_count() for y in words)
                              for x in words)
        for bits in range(1 << (m+1)):
            table = tuple((bits >> t) & 1 for t in range(m+1))
            direct = rank(sum(table[t] << j for j, t in enumerate(row))
                          for row in intersections)
            coefficients = tuple(sum(comb(e, t) * table[t]
                                     for t in range(e+1)) & 1
                                 for e in range(m+1))
            expected = 0
            for h, mu in multiplicities(m).items():
                terms = tuple(d for d in submasks(h) if coefficients[m-d])
                expected += mu * rank(multiplication_columns(h, terms))
            assert direct == expected, (m, bits, direct, expected)
            count += 1
    return count


def main():
    # Ordering: first, second, sum, joint image, image intersection, product.
    assert operations(15, (3,), (12,)) == (4, 4, 6, 7, 1, 1)
    assert operations(15, (11, 12), (12,)) == (4, 4, 2, 5, 3, 0)
    assert operations(7, (3, 4), (4,)) == (4, 4, 2, 5, 3, 1)
    first = ambient_operations(15, (3,), (12,))
    second = ambient_operations(15, (11, 12), (12,))
    assert first == (12093004, 4060, 12097062, 12097063, 1, 1)
    assert second == (23780, 4060, 19722, 23781, 4059, 0)
    print("Block C_12, C_3:", operations(15, (3,), (12,)))
    print("Block K_(1,4), C_3:", operations(15, (11, 12), (12,)))
    print("Ambient C_12, C_3:", first)
    print("Ambient K_(1,4), C_3:", second)
    print("Literal full-matrix pair checks passed:", literal_checks())
    print("Literal shifted pair at m=7:", shifted_pair_literal_check())
    print("Literal arbitrary-table checks passed:", arbitrary_table_checks())
    for m in range(1, 81):
        assert character_multiplicities(m) == multiplicities(m), m
    print("Independent character multiplicities agree for m=1..80.")
    print("Ambient dimension at m=15:", comb(30, 15))


if __name__ == "__main__":
    main()
