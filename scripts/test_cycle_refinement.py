"""Cross-check the DP against direct integer orbits and the earlier bound."""
import unittest
from fractions import Fraction as F

from math import floor as floor_value
from cycle_refinement import backward_cost, cap_histogram, certificate, ceiling, UNIT


def enumerate_starts(floor, length, threshold):
    """Sum true costs on admissible starts, without a parity-word relaxation."""
    count = 0
    first_cost = minimum_cost = F(0)
    c = F(threshold, UNIT)
    for start in range(floor, 2 * floor):
        if start % 2 == 0 or start % 3 == 0:
            continue
        y = start
        balance = F(0)
        minimum = F(1)
        for _ in range(length):
            if y < floor:
                break
            balance += F(floor, y) - c
            if balance <= 0:
                break
            minimum = min(minimum, balance)
            y = 3 * y + 1
            y //= y & -y
        else:
            count += 1
            first_cost += F(floor, start) - c
            minimum_cost += minimum
    return count, first_cost, minimum_cost


class CycleBounds(unittest.TestCase):
    def test_cap_histogram(self):
        self.assertEqual(cap_histogram({-5: 3, 0: 1, -1: 4}, 3), {0: 1, -1: 2})
        self.assertEqual(cap_histogram({2: 1, 5: 2}, 9), {2: 1, 5: 2})

    def test_explicit_tree(self):
        # Tiny trees with no DP state merging. Sort all descendant scores
        # at each prefix, using the entire prefix to compute each score.
        reduced = False
        for floor in (256, 4096):
            for length in (4, 7, 10):
                for unit in (500, 4000):
                    cutoff = 303 * (unit // 500)
                    cuts = sorted({F(1), F(2)} | {
                        F(2**(3**j).bit_length(), 3**j) for j in range(1, length)})
                    for u, v in zip(cuts, cuts[1:]):
                        low = u - F(length, floor)
                        first = min(F(1), 1 / low) - F(cutoff, unit)
                        if first <= 0:
                            continue
                        hs = [floor_value(3**j * u).bit_length()-1 for j in range(length)]

                        def descend(j, a, balance, best):
                            w = min(unit, ceiling(F(unit * 2**a, 3**j) / low))
                            balance += w - cutoff
                            if balance <= 0:
                                return []
                            best = min(best, F(balance, unit))
                            k = ceiling((v-u) * floor / 2**(a+1))
                            capacity = k - k//3
                            if j == length-1:
                                return [best] * capacity
                            scores = [score for b in range(a+1, hs[j+1]+1)
                                      for score in descend(j+1, b, balance, best)]
                            return sorted(scores, reverse=True)[:capacity]

                        expected = descend(0, 0, 0, first)
                        args = (hs, u, v, first, floor, cutoff, unit)
                        count, cost = backward_cost(*args, prefix_caps=True)
                        self.assertEqual((count, cost), (len(expected), sum(expected)))
                        reduced |= cost < backward_cost(*args)[1]
        self.assertTrue(reduced)

    def test_word_costs(self):
        # Independent forward enumeration of all positive-prefix words.
        # Unlike direct orbit tests, this checks exact equality with the
        # relaxed certificate, including rounded costs and multiplicities.
        floor = 2**24
        for length in (1, 4, 8, 12):
            for unit in (500, 4000):
                cutoff = 304 * (unit // 500)
                cuts = sorted({F(1), F(2)} | {
                    F(2**(3**j).bit_length(), 3**j) for j in range(1, length)})
                for u, v in zip(cuts, cuts[1:]):
                    low = u - F(length, floor)
                    first = min(F(1), 1 / low) - F(cutoff, unit)
                    if first <= 0:
                        continue
                    hs = [floor_value(3**j * u).bit_length() - 1 for j in range(length)]
                    paths = [(0, 0, first)]
                    for j in range(length):
                        keep = []
                        for a, balance, best in paths:
                            for b in range(a + (j > 0), hs[j]+1):
                                w = min(unit, ceiling(F(unit * 2**b, 3**j) / low))
                                s = balance + w - cutoff
                                if s > 0:
                                    keep.append((b, s, min(best, F(s, unit))))
                        paths = keep
                    total, cost = 0, F(0)
                    for a, _, best in paths:
                        k = ceiling((v-u) * floor / 2**(a+1))
                        total += k - k//3
                        cost += best * (k - k//3)
                    self.assertEqual(backward_cost(hs, u, v, first, floor, cutoff, unit),
                                     (total, cost))

    def test_direct_comparison(self):
        saved = False
        for floor in (256, 1024, 4096):
            for length in (2, 4, 6, 8, 10):
                for threshold in (290, 303, 304, 305, 306, 325):
                    with self.subTest(M=floor, N=length, C=threshold):
                        n, first, best = enumerate_starts(floor, length, threshold)
                        args = dict(M=floor, N=length, C=threshold, MIN_PERIOD=1)
                        count, new = certificate(**args)
                        uncapped_count, uncapped = certificate(prefix_caps=False, **args)
                        merged_count, merged = certificate(backward=False, **args)
                        coarse_count, coarse = certificate(precision=1, **args)
                        old_count, old = certificate(prefix_cost=False, **args)
                        self.assertEqual(uncapped_count, old_count)
                        self.assertEqual(uncapped_count, merged_count)
                        self.assertLessEqual(count, uncapped_count)
                        self.assertLessEqual(new, uncapped)
                        self.assertLessEqual(count, coarse_count)
                        self.assertLessEqual(new, coarse)
                        self.assertLessEqual(new, merged)
                        self.assertLessEqual(merged, old)
                        self.assertLessEqual(n, count)
                        self.assertLessEqual(F(threshold, UNIT) + first, old)
                        self.assertLessEqual(F(threshold, UNIT) + best, new)
                        self.assertLessEqual(new, old)
                        saved |= best < first and new < old
        self.assertTrue(saved)

    def test_previous_bound(self):
        count, mean = certificate(N=42, C=306, prefix_cost=False, precision=1)
        self.assertEqual((count, ceiling(mean * 10**9)), (3860312043, 622873837))

    def test_minimum_prefix(self):
        count, mean = certificate(N=42, C=306, backward=False, precision=1)
        self.assertEqual((count, ceiling(mean * 10**9)), (3860312043, 618625933))

    def test_forward_certificate(self):
        count, mean = certificate(N=42, C=305, backward=False, precision=1)
        self.assertEqual((count, ceiling(mean * 10**9)), (4752456728, 618291129))

    def test_backward_certificate(self):
        count, mean = certificate(N=42, C=305, precision=1, prefix_caps=False)
        self.assertEqual((count, ceiling(mean * 10**9)), (4752456728, 617909518))

    def test_previous_default(self):
        count, mean = certificate(N=42, C=304, prefix_caps=False)
        self.assertEqual((count, ceiling(mean * 10**9)), (5462428519, 616969263))

    def test_default_certificate(self):
        count, mean = certificate()
        self.assertEqual((count, ceiling(mean * 10**9)), (5300771498, 614910911))


if __name__ == "__main__":
    unittest.main()
