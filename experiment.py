"""Run with Python 3.10+ and no dependencies. This is a finite check only."""

from collections import Counter
from math import gcd


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def subset_bits(values: list[int]) -> int:
    bits = 1
    for d in values:
        bits |= bits << d
    return bits


def quasi_practical(a: int) -> bool:
    proper = divisors(a)[:-1]
    return subset_bits(proper) == (1 << (sum(proper) + 1)) - 1


def balanced(values: list[int]) -> bool:
    total = sum(values)
    return total % 2 == 0 and bool((subset_bits(values) >> (total // 2)) & 1)


def peak(b: int, bound: int) -> int:
    """For odd bound, return the minimum absolute top coefficient, or 0."""
    bits, offset = 1, 0
    for d in divisors(b)[:-1]:
        # A coefficient 2*j - bound adds 2*j*d to the shifted bit index.
        # The bit at offset + x records a signed subtotal x.
        next_bits = 0
        for j in range(bound + 1):
            next_bits |= bits << (2 * j * d)
        bits = next_bits
        offset += bound * d
    # Simultaneous negation allows the top coefficient to be negative.
    for t in range(1, bound + 1, 2):
        if (bits >> (offset + b * t)) & 1:
            return t
    return 0


def main() -> None:
    bases = [a for a in range(2, 81, 2) if quasi_practical(a)]
    peaks: Counter[int] = Counter()
    counts: Counter[str] = Counter()
    for a in bases:
        sigma = sum(divisors(a))
        for b in range(1, 161, 2):
            if gcd(a, b) != 1:
                continue
            values = divisors(a * b)
            actual = balanced(values), balanced(values[:-1])
            if sigma % 2:
                t = peak(b, sigma)
                peaks[t] += 1
                predicted = t > 0, 0 < t <= sigma - a
            else:
                counts["even_sigma"] += 1
                predicted = True, True
            counts["pairs"] += 1
            counts["Z"] += actual[0]
            counts["H"] += actual[1]
            if actual != predicted:
                raise AssertionError((a, b, sigma, actual, predicted))
    print("Finite cross-check only. No experiment is used by the Lean proofs.")
    print("Positive even quasi-practical a <= 80, odd 1 <= b <= 160, gcd(a,b) = 1")
    print(f"Bases = {len(bases)}, pairs = {counts['pairs']}")
    print(f"Pairs with even sigma(a) = {counts['even_sigma']}, odd = {peaks.total()}")
    print(f"Odd-sigma peak frequencies (0 means infeasible) = {dict(sorted(peaks.items()))}")
    print(f"Direct Z = {counts['Z']}, direct H = {counts['H']}")
    print(f"Comparisons = {2 * counts['pairs']}, mismatches = 0")


if __name__ == "__main__":
    main()
