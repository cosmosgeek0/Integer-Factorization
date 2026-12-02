#!/usr/bin/env python3
"""Independent finite checks for the arithmetic manuscript.

Run with Python 3.8 or newer using only its standard library:
    python3 factoring-arithmetic-check.py

The checks construct the theta series and Dickson polynomials directly.
Known factors supply oracle fixtures only in the signed-residue decoder
test. The decoder itself receives the product and a coefficient callback.
There is no network access or file output.

These finite checks cover coefficient identities and the residue decoder.
They do not implement LLL, significant Fourier recovery, or a fast
coefficient evaluator. The manuscript supplies their separate proofs and
resource analysis.
"""

import argparse
from math import comb, isqrt
from time import perf_counter


def multiply_binary_polynomials(left, right):
    """Multiply polynomials over F_2, encoded by coefficient bit masks."""
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def divisor_mark(divisor, mask):
    """The binomial mark for marker degree 2*mask+1 on an odd divisor."""
    half = (divisor - 1) // 2
    return int(((half + mask) & (2 * mask)) == 2 * mask)


def gray_bit(divisor, position):
    half = (divisor - 1) // 2
    return ((half >> position) ^ (half >> (position + 1))) & 1


def mark_from_runs(divisor, mask):
    """Compute the proposed mark by the consecutive runs of mask bits."""
    result = 1
    position = 0
    remaining = mask
    while remaining:
        while not remaining & 1:
            remaining >>= 1
            position += 1
        first = position
        while remaining & 1:
            remaining >>= 1
            position += 1
        last = position - 1
        result &= gray_bit(divisor, last)
        for interior in range(first, last):
            result &= 1 ^ gray_bit(divisor, interior)
    return result


def check_fixed_theta_coefficients():
    limit = 256
    theta = [0] * (limit + 1)
    current, following = 1, 3  # Q_0=1 and Q_1=1+v.
    index = 0
    while index * (index + 1) // 2 <= limit:
        theta[index * (index + 1) // 2] = current
        current, following = following, (following << 1) ^ current
        index += 1

    positive_support = [degree for degree in range(1, limit + 1)
                        if theta[degree]]
    quotient = [0] * (limit + 1)
    for degree in range(1, limit + 1):
        coefficient = theta[degree] if degree & 1 else 0
        for shift in positive_support:
            if shift > degree:
                break
            coefficient ^= multiply_binary_polynomials(
                theta[shift], quotient[degree - shift]
            )
        quotient[degree] = coefficient

    masks = [mask for mask in range(1, 64)
             if bin(mask).count("1") <= 2]
    comparisons = 0
    for number in range(1, limit + 1):
        for mask in masks:
            marker = 2 * mask + 1
            expected = 0
            for divisor in range(1, number + 1):
                if number % divisor or (number // divisor) % 2 == 0:
                    continue
                if divisor < marker or (divisor - marker) % 2:
                    continue
                expected ^= comb((divisor + marker) // 2 - 1,
                                 marker - 1) % 2
            actual = (quotient[number] >> marker) & 1
            assert actual == expected, ("fixed theta", number, marker)
            comparisons += 1
    return comparisons


def check_run_identity():
    comparisons = 0
    for divisor in range(1, 2048, 2):
        for mask in range(1, 128):
            expected = comb((divisor - 1) // 2 + mask, 2 * mask) % 2
            assert divisor_mark(divisor, mask) == expected
            assert expected == mark_from_runs(divisor, mask), (
                "run identity", divisor, mask
            )
            comparisons += 1
    return comparisons


def roots_of_odd_square(target, precision):
    roots = [1]
    for bit in range(1, precision):
        modulus = 1 << (bit + 1)
        roots = [candidate
                 for root in roots
                 for candidate in (root, root + (1 << bit))
                 if (candidate * candidate - target) % modulus == 0]
    return roots


def decode_signed_residues(number, precision, oracle):
    """Recover at most four residues using only the product and query bits."""
    width = precision - 2
    modulus = 1 << precision
    queries = 0

    def corrected(mask):
        nonlocal queries
        marker = 2 * mask + 1
        assert bin(mask).count("1") in (1, 2) and marker < modulus
        queries += 1
        return oracle(marker) ^ divisor_mark(1, mask) ^ divisor_mark(number, mask)

    xor_word = [corrected(1 << position) for position in range(width)]
    if not any(xor_word):
        assert number % 8 in (1, 7)
        target = number if number % 8 == 1 else -number
        return set(roots_of_odd_square(target, precision)), queries, True

    pivot = xor_word.index(1)
    selected = [0] * width
    selected[pivot] = 1
    for position in range(width):
        if position == pivot:
            continue
        selected[position] = corrected((1 << pivot) | (1 << position))
        if abs(position - pivot) == 1:
            selected[position] ^= xor_word[max(position, pivot)]
    other = [left ^ right for left, right in zip(selected, xor_word)]

    residues = set()
    for word in (selected, other):
        half = 0
        bit = 0  # Choose the highest bit of (d-1)/2 to be zero.
        for position in range(width - 1, -1, -1):
            bit ^= word[position]
            half |= bit << position
        residue = 2 * half + 1
        residues.add(residue)
        residues.add((-residue) % modulus)
    return residues, queries, False


def check_signed_decoder():
    primes = [number for number in range(3, 252, 2)
              if all(number % trial for trial in range(2, isqrt(number) + 1))]
    comparisons = collisions = query_count = 0
    for position, left in enumerate(primes):
        for right in primes[position + 1:]:
            number = left * right

            def fixture_oracle(marker):
                mask = (marker - 1) // 2
                return sum(divisor_mark(divisor, mask)
                           for divisor in (1, left, right, number)) % 2

            for precision in range(3, 11):
                residues, queries, collision = decode_signed_residues(
                    number, precision, fixture_oracle
                )
                modulus = 1 << precision
                assert left % modulus in residues and right % modulus in residues, (
                    "signed decoder", left, right, precision, residues
                )
                assert len(residues) <= 4
                assert queries <= 2 * (precision - 2)
                comparisons += 1
                collisions += collision
                query_count += queries
    return comparisons, collisions, query_count


def check_dickson_windows():
    comparisons = 0
    for precision in range(3, 8):
        modulus = 1 << precision
        marker = 1 + modulus // 4
        truncation_mask = (1 << (marker + 1)) - 1
        max_degree = (modulus - 1) ** 2
        dickson = [0, 2]  # D_0=0 and D_1=v.
        for degree in range(2, max_degree + 1):
            dickson.append(((dickson[-1] << 1) ^ dickson[-2]) & truncation_mask)

        for multiplier in range(1, modulus, 2):
            substituted_variable = dickson[multiplier]
            previous, current = 0, substituted_variable
            for divisor in range(1, modulus):
                if divisor & 1:
                    assert current == dickson[multiplier * divisor], (
                        "Dickson composition", precision, multiplier, divisor
                    )
                    residue = multiplier * divisor % modulus
                    expected = int(modulus // 4 <= residue < 3 * modulus // 4)
                    assert (current >> marker) & 1 == expected, (
                        "Dickson window", precision, multiplier, divisor
                    )
                    comparisons += 1
                previous, current = current, (
                    multiply_binary_polynomials(substituted_variable, current)
                    ^ previous
                ) & truncation_mask
    return comparisons


def unary_theta_coefficients(level, residue, limit):
    theta = [0] * (limit + 1)
    for first, step in ((0, -1), (1, 1)):
        index = first
        while True:
            degree = level * index * (index - 1) // 2 + residue * index
            if degree > limit:
                break
            theta[degree] ^= 1
            index += step
    support = [degree for degree in range(1, limit + 1) if theta[degree]]
    quotient = [0] * (limit + 1)
    for degree in range(1, limit + 1):
        value = theta[degree] if degree & 1 else 0
        for shift in support:
            if shift > degree:
                break
            value ^= quotient[degree - shift]
        quotient[degree] = value
    return quotient


def check_unary_theta_coefficients():
    comparisons = 0
    for level in (3, 5, 7, 11, 13, 17, 19, 23):
        for residue in range(1, (level + 1) // 2):
            quotient = unary_theta_coefficients(level, residue, 128)
            for number in range(1, 129):
                expected = sum(number % divisor == 0
                               and divisor % level in (0, residue, level - residue)
                               for divisor in range(1, number + 1, 2)) % 2
                assert quotient[number] == expected, (
                    "unary theta", level, residue, number
                )
                comparisons += 1
    return comparisons


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    started = perf_counter()
    fixed = check_fixed_theta_coefficients()
    runs = check_run_identity()
    decodes, collisions, queries = check_signed_decoder()
    dickson = check_dickson_windows()
    unary = check_unary_theta_coefficients()
    print("Fixed bivariate quotient coefficients:", fixed)
    print("General binomial/Gray run identities:", runs)
    print("Signed-residue decodes:", decodes)
    print("Collision cases within those decodes:", collisions)
    print("Oracle calls within those decodes:", queries)
    print("Dickson substitutions and middle-half windows:", dickson)
    print("Scalar unary-theta coefficients:", unary)
    print("All independent finite checks passed.")
    print("LLL and significant Fourier recovery are justified by the manuscript proofs.")
    print("Elapsed seconds: {:.3f}".format(perf_counter() - started))


if __name__ == "__main__":
    main()
