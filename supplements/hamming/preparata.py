"""Exact two-bit covering by quaternary checks plus two binary repairs.

Examples
    python3 preparata.py --hex 0 --check
    python3 preparata.py --compact --hex 123456789ab --check
    python3 preparata.py --j 3 --hex deadbeef

Bits 2*i and 2*i+1 form the Gray pair indexed by i. Bit zero is
rightmost. For the compact variant an independent 41-column certificate
replaces a 48-column direct decomposition of the nine-bit high digit.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb
from random import Random

from expand import Field

# Raw output from search.cpp 41 9 1 800000 100, attempt 2, step 147353.
COMPACT = (0, 70, 73, 347, 194, 385, 419, 286, 412, 368, 59, 430, 203, 124,
           84, 180, 505, 336, 108, 326, 33, 337, 203, 410, 426, 335, 490, 197,
           190, 422, 230, 39, 261, 46, 69, 146, 6, 263, 455, 409, 310)
GRAY = (0, 1, 3, 2)  # its own inverse


def supplement_pairs(columns, q):
    out = [None] * q
    for i, a in enumerate(columns):
        if not (0 <= a < q):
            raise ValueError("Check column outside the field.")
        for k in range(i):
            z = a ^ columns[k]
            if out[z] is None:
                out[z] = (i, k)
    if None in out:
        raise ValueError("Some high digit has no two distinct repair positions.")
    return out


class TwoFlip:
    def __init__(self, j=4, compact=False):
        if j not in range(1, 6) or compact and j != 4:
            raise ValueError("Use j = 1 to 5. Compact mode requires j = 4.")
        self.j = j
        self.q = 2**(2*j+1)
        self.m = 2*self.q
        self.field = Field(self.q)
        self.repairs = COMPACT if compact else tuple(range(1 << j)) + tuple(
            a << j for a in range(2 << j))
        self.n = self.m + len(self.repairs)
        self.degree = 4*j+3
        self.pairs = supplement_pairs(self.repairs, self.q)

    def square(self, a):
        return self.field.mul(a, a)

    def add(self, a, b):
        t, x, y = a
        u, r, s = b
        return (t+u) % 4, x ^ r, y ^ s ^ self.field.mul(x, r)

    def column(self, i, mult):
        return mult % 4, i if mult & 1 else 0, self.square(i) if mult & 2 else 0

    def syndrome(self, word):
        if word < 0 or word.bit_length() > self.n:
            raise ValueError(f"Supply a nonnegative word of at most {self.n} bits.")
        main, extra = word & ((1 << self.m)-1), word >> self.m
        t = x = y = 0
        while main:
            index = ((main & -main).bit_length()-1) // 2
            value = (main >> (2*index)) & 3
            main ^= value << (2*index)
            t, x, y = self.add((t, x, y), self.column(index, GRAY[value]))
        while extra:
            bit = extra & -extra
            y ^= self.repairs[bit.bit_length()-1]
            extra ^= bit
        return t, x, y

    def solve(self, t, x, y):
        """Return Gray rotations and reserve flips adding (t, x, y), t even."""
        if t == 0:
            if x == 0:
                return (), self.pairs[y]
            b = self.field.div(y, x)
            return ((b ^ x, 1), (b, -1)), ()
        if t != 2:
            raise ValueError("The first check change must be even.")
        if x == 0:
            a = y
            for _ in range(2*self.j):
                a = self.square(a)
            return ((a, 2),), ()
        z = self.field.div(y, self.square(x))
        h = p = z
        for _ in range(self.j):
            p = self.square(self.square(p))
            h ^= p
        sign = 1 if self.square(h) ^ h == z else -1
        a = self.field.mul(x, h)
        return ((a, sign), (a ^ x, sign)), ()

    def contains(self, word):
        return self.syndrome(word) in ((0, 0, 0), (1, 0, 0))

    def witness(self, word):
        t, x, y = self.syndrome(word)
        rotations, flips = self.solve(t & 2, x, y ^ self.square(x))
        out = word
        for i, r in rotations:
            a = (out >> (2*i)) & 3
            b = GRAY[(GRAY[a]+r) % 4]
            out ^= (a ^ b) << (2*i)
        for k in flips:
            out ^= 1 << (self.m+k)
        if (word ^ out).bit_count() != 2 or not self.contains(out):
            raise ArithmeticError("Invalid covering witness.")
        return out

    def density(self, ball=False):
        volume = comb(self.n, 2)+(self.n+1 if ball else 0)
        return Fraction(volume, 1 << self.degree)

    def check(self):
        # Verify Gray contributions in each of the four symbol states.
        for a in range(self.q):
            for state in range(4):
                for step in (1, 2, -1):
                    end = (state+step) % 4
                    if (GRAY[state]^GRAY[end]).bit_count() != abs(step):
                        raise ArithmeticError("Wrong rotation distance.")
                    if self.add(self.column(a, state), self.column(a, step)) != self.column(a, end):
                        raise ArithmeticError("Wrong Gray increment.")
        # Each even change occurs for two raw syndrome values, one per parity.
        for t in (0, 2):
            for x in range(self.q):
                for y in range(self.q):
                    rotations, flips = self.solve(t, x, y)
                    if len({a for a, _ in rotations}) != len(rotations) or len(set(flips)) != len(flips):
                        raise ArithmeticError("Repeated coordinate.")
                    if sum(abs(i) for _, i in rotations) + len(flips) != 2:
                        raise ArithmeticError("Wrong distance.")
                    delta = (0, 0, 0)
                    for a, i in rotations:
                        delta = self.add(delta, self.column(a, i))
                    for f in flips:
                        delta = self.add(delta, (0, 0, self.repairs[f]))
                    if delta != (t, x, y):
                        raise ArithmeticError(f"Failed at {t, x, y}.")
                    for r in range(2):
                        if self.add((t+r, x, y ^ self.square(x)), delta) != (r, 0, 0):
                            raise ArithmeticError("Wrong final check.")
        rng = Random(1072)
        samples = [0, (1 << self.n)-1] + [rng.getrandbits(self.n) for _ in range(128)]
        for w in samples:
            self.witness(self.witness(w))
        print(f"Checked {4*self.q**2:,} syndromes, {12*self.q:,} local rotations"
              f" and {2*len(samples):,} whole-word witnesses including centers.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--j", type=int, default=4, choices=range(1, 6))
    parser.add_argument("--hex", type=lambda x: int(x, 16))
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.compact and args.j != 4:
        parser.error("--compact needs --j 4.")
    code = TwoFlip(args.j, args.compact)
    print(f"{code.n} bits, 2^{code.n-code.degree} centers.")
    for name in ("sphere", "ball"):
        d = code.density(name == "ball")
        print(f"{name} density {d} = {float(d):.9f}")
    if args.hex is not None:
        if args.hex < 0 or args.hex.bit_length() > code.n:
            parser.error(f"Supply a nonnegative word of at most {code.n} bits.")
        w = code.witness(args.hex)
        flips = [i for i in range(code.n) if (args.hex^w) >> i & 1]
        print(f"Flip zero-based positions {flips} from the right.")
        print(f"Center in hex: {w:x}")
    if args.check:
        code.check()


if __name__ == "__main__":
    main()
