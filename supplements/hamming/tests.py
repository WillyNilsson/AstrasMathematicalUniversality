"""Regression checks. Run with python3 tests.py in the supplement directory."""
from fractions import Fraction
from random import Random
import unittest

from design import Cover, DATA
from emit import witness_table
from expand import Field, Expanded
from nested import construct, wide_columns
from threshold import accuracy_parameter, cutoffs, floor_log2


class Checks(unittest.TestCase):
    def test_repairs(self):
        rng = Random(2601)
        codes = {21: 16, 74: 64, 276: 256, 1064: 1024, 4169: 4096,
                 16551: 16384, 65811: 65536, 1049639: 1048576}
        for n, core in codes.items():
            with self.subTest(length=n):
                code = construct(n)
                self.assertEqual((code.n, code.m), (n, core))
                self.assertEqual(2 << code.h, core**2)
                for target in (0, (1 << code.h)-1, rng.getrandbits(code.h)):
                    x = sum(1 << i for i in rng.sample(range(n), 17))
                    for _ in range(2):
                        y = code.witness(x, target)
                        self.assertEqual((x ^ y).bit_count(), 2)
                        self.assertEqual(code.label(y), target)
                        x = y
                with self.assertRaises(ValueError):
                    code.witness(0, 1 << code.h)
                with self.assertRaises(ValueError):
                    code.witness(1 << n, 0)
        columns = list(wide_columns())
        self.assertEqual(len(columns), 168)
        self.assertEqual({a ^ b for i, a in enumerate(columns) for b in columns[:i]},
                         set(range(8192)))

    def test_examples(self):
        words = 0
        for n in DATA:
            for short in (False, True):
                code = Cover(n, short)
                stats = code.check()
                self.assertEqual(sum(stats.values()), 1 << code.n)
                words += sum(stats.values())
                self.assertGreater(min(stats), 0)
        self.assertEqual(words, 45312)

    def test_reject(self):
        broken = DATA[14].copy()
        broken["colors"] = [0]*14
        with self.assertRaises(ValueError):
            witness_table(broken)
        for width in (0, 3, 5, 6, 9):
            with self.assertRaises(ValueError):
                Field(width)
        with self.assertRaises(ValueError):
            Expanded(14, 4)
        with self.assertRaises(ValueError):
            Expanded().witness(1 << 112)

    def test_scaled(self):
        count = 0
        for n, width in [(9, 4), (10, 4), (12, 16), (13, 8), (14, 8)]:
            for short in (False, True):
                code = Expanded(n, width, short)
                count += code.check()
                self.assertEqual(code.size, len(DATA[n]["targets"]) << (code.n-code.d))
        self.assertEqual(count, 237568)
        self.assertEqual(Expanded().density(), Fraction(6993, 4096))
        self.assertEqual(Expanded().size, 9 << 97)
        self.assertEqual(Expanded(short=True).size, 9 << 96)

    def test_field_and_padding(self):
        # Exhaust the smaller fields and sample larger ones with a fixed seed.
        rng = Random(172)
        checked = 0
        for v in Field.POLY:
            q = 1 << v
            f = Field(q)
            for x in range(1, q):
                inverse = f.div(1, x)
                self.assertEqual(f.mul(x, inverse), 1)
            for short in (False, True):
                code = Expanded(9, q, short, padding=17)
                for _ in range(12):
                    # Sparse words ensure the largest test stays inexpensive.
                    word = sum(1 << i for i in rng.sample(range(code.n), 13))
                    y = code.witness(word)
                    self.assertTrue(code.contains(y))
                    self.assertIn((word ^ y).bit_count(), (1, 2) if short else (2,))
                    self.assertEqual(word >> (code.n-17), y >> (code.n-17))
                    checked += 1
        self.assertEqual(checked, 264)

    def test_cutoffs(self):
        self.assertEqual(accuracy_parameter(2, Fraction(1, 10)), 208)
        for r in range(1, 7):
            for d in (1, 2, 10, 100):
                u = accuracy_parameter(r, Fraction(1, d))
                self.assertLessEqual(d*(u+4)**(2*r+1), (d+1)*u**(2*r+1))
                self.assertGreater(d*(u+3)**(2*r+1), (d+1)*(u-1)**(2*r+1))
        for small in (0, 1, 4, 17, 100, 10000):
            for factor in range(1, 51):
                for power in range(30):
                    exact = (small + factor*2**power).bit_length()-1
                    self.assertEqual(floor_log2(small, factor, power), exact)
        rows = list(cutoffs(2, 208))
        self.assertEqual(rows[-1][-1], 184943290109078671548829562568704097)
        self.assertGreater(rows[0][-1], rows[1][-1])
        self.assertGreater(rows[1][-1], rows[2][-1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
