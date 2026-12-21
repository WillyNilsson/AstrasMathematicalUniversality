"""Exact two-flip colorings using one repair coordinate from the core.

Examples (bits and changes are numbered from the right, starting at zero)
    python3 nested.py --length 1064 --hex 0 --check
    python3 nested.py --length 65811 --hex deadbeef --color 5ac
    python3 nested.py --length 1049639 --hex 123456789ab --check

The preimage of any fixed color is a binary exact-two cover. This
implementation never materializes the set of centers. Supply --output
for a hexadecimal center when the word is too long to print.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb
from pathlib import Path
from random import Random

from expand import Field
from preparata import COMPACT, GRAY, TwoFlip, supplement_pairs


class Extension(Field):
    # The constructor verifies a complete cycle in the polynomial basis.
    POLY = {**Field.POLY, 13: 0x201B, 15: 0x8003, 19: 0x80027}


# The explicit lists in Astra/SeedRepair.lean. A direction equal to 8
# denotes the vertical axis over the field of order 8.
SMALL = (0, 1, 2, 4, 8, 16, 3, 5, 6, 31, 0)
SEVEN = (97, 36, 39, 67, 107, 49, 25, 127, 82, 25, 96, 17,
         10, 102, 61, 63, 56, 33, 14, 22, 11)
DIRECTIONS = (0, 2, 4, 7, 7, 7, 7, 5, 8, 6, 6, 4, 6, 8, 8, 5, 8, 1, 4, 2, 3)


def wide_columns():
    """Return all 168 binary columns with 13-bit syndromes."""
    field = Field(8)
    if {a ^ b for a, i in zip(SEVEN, DIRECTIONS, strict=True)
            for b, j in zip(SEVEN, DIRECTIONS, strict=True) if i != j} != set(range(128)):
        raise ArithmeticError("Two distinct directions are required in each row.")
    for column, slope in zip(SEVEN, DIRECTIONS, strict=True):
        for u in range(8):
            x, y = (0, u) if slope == 8 else (u, field.mul(slope, u))
            yield (column << 6) | (x << 3) | y


def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def check_word(word, n):
    if word < 0 or word.bit_length() > n:
        raise ValueError(f"Supply a nonnegative input of at most {n} bits.")


class Table:
    def __init__(self, h, columns):
        self.h = h
        self.n = len(columns)
        self.columns = columns
        self.pairs = supplement_pairs(columns, 2**h)

    def label(self, word):
        check_word(word, self.n)
        result = 0
        for i in positions(word):
            result ^= self.columns[i]
        return result

    def change(self, word, target):
        check_word(target, self.h)
        i, k = self.pairs[self.label(word) ^ target]
        return (1 << i) | (1 << k)


class Nested:
    # Each non-exceptional change takes place in the core. The finite
    # field and its equation solver are shared with the direct variant.
    add = TwoFlip.add
    square = TwoFlip.square
    column = TwoFlip.column
    solve = TwoFlip.solve

    def __init__(self, inner):
        if inner.h % 2 != 1:
            raise ValueError("An odd extension degree is required.")
        self.inner = inner
        self.j = (inner.h-1)//2
        self.q = 1 << inner.h
        self.m = 2*self.q
        self.n = self.m+inner.n-1
        self.h = 1+2*inner.h
        self.field = Extension(self.q)

    def core(self, word):
        # Repeated shifts on a million-bit integer would be quadratic.
        # Read four Gray pairs per byte. For the zero word skip the loop.
        main = word & ((1 << self.m)-1)
        data = main.to_bytes((main.bit_length()+7)//8, "little")
        t = x = y = 0
        for b, octet in enumerate(data):
            if not octet:
                continue
            for k in range(4):
                digit = GRAY[(octet >> (2*k)) & 3]
                if not digit:
                    continue
                i = 4*b+k
                if digit & 1:
                    y ^= self.field.mul(x, i)
                    x ^= i
                if digit & 2:
                    y ^= self.square(i)
                t += digit
        return t % 4, x, y

    def signature(self, word):
        check_word(word, self.n)
        t, x, y = self.core(word)
        tail = word >> self.m
        extended = (tail << 1) | (tail.bit_count() & 1)
        tag = self.inner.label(extended)
        return t, x, y ^ tag, extended, tag

    def label(self, word):
        t, x, y, _, _ = self.signature(word)
        return ((t//2)*self.q + x)*self.q + y

    def route(self, t, x, y, extended, tag, target):
        check_word(target, self.h)
        block, last = divmod(target, self.q)
        side, low = divmod(block, self.q)
        a = (2*side - (t & 2)) % 4
        b = low ^ x
        c = y ^ last ^ self.field.mul(x, b)
        if a or b:
            rotations, _ = self.solve(a, b, c)
            return rotations, 0
        inner_change = self.inner.change(extended, tag ^ c)
        rotations = ((0, 1-2*(t & 1)),) if inner_change & 1 else ()
        return rotations, inner_change >> 1

    def change(self, word, target):
        rotations, tail_change = self.route(*self.signature(word), target)
        mask = tail_change << self.m
        for i, rot in rotations:
            state = (word >> (2*i)) & 3
            new = GRAY[(GRAY[state]+rot) % 4]
            mask ^= (state ^ new) << (2*i)
        return mask

    def witness(self, word, target):
        mask = self.change(word, target)
        end = word ^ mask
        if mask.bit_count() != 2 or self.label(end) != target:
            raise ArithmeticError("Invalid covering witness.")
        return end

    def density(self, ball=False):
        volume = comb(self.n, 2)+(self.n+1 if ball else 0)
        return Fraction(volume, 1 << self.h)

    def check(self):
        # In a very large field a full syndrome table is impractical.
        # Small cores are exhaustive in the two field digits and Z4
        # for the zero target. Larger ones use deterministic samples.
        rng = Random(31*self.n)
        if self.q <= 512:
            tests = ((t, x, y, 0) for t in range(4)
                     for x in range(self.q) for y in range(self.q))
            kind = "all raw syndromes to target zero"
        else:
            tests = ((rng.randrange(4), rng.randrange(self.q), rng.randrange(self.q),
                      rng.getrandbits(self.h)) for _ in range(100_000))
            kind = "sampled syndrome and target pairs"
        count = 0
        for t, x, y, target in tests:
            self.check_route(t, x, y, 0, target)
            count += 1
        print(f"Checked {count:,} routes ({kind}).")
        special = 0
        for _ in range(64):
            extended = rng.getrandbits(self.inner.n-1) << 1
            extended |= extended.bit_count() & 1
            for t in range(4):
                x = rng.randrange(self.q)
                y = rng.randrange(self.q)
                z = rng.randrange(self.q)
                for target in (((t//2)*self.q+x)*self.q+z, ((t//2)*self.q+x)*self.q+y):
                    self.check_route(t, x, y, extended, target)
                    special += 1
        samples = [0, (1 << self.n)-1] + [rng.getrandbits(self.n)
                   for _ in range(3 if self.n > 100_000 else 32)]
        for w in samples:
            a = rng.getrandbits(self.h)
            v = self.witness(w, a)
            self.witness(v, a)
            self.witness(w, 0)
        print(f"Checked {special} repair routes and {3*len(samples)} whole-word "
              "witnesses including centers.")
        if isinstance(self.inner, Nested):
            self.inner.check()

    def check_route(self, t, x, y, extended, target):
        tag = self.inner.label(extended)
        rotations, tail = self.route(t, x, y, extended, tag, target)
        if len(set(i for i, _ in rotations)) != len(rotations):
            raise ArithmeticError("Repeated Gray pair.")
        if tail.bit_count()+sum(abs(r) for _, r in rotations) != 2:
            raise ArithmeticError("Wrong number of flips.")
        for i, r in rotations:
            t, x, y = self.add((t, x, y), self.column(i, r))
        if tail:
            new = extended ^ (tail << 1) ^ (tail.bit_count() & 1)
            y ^= tag ^ self.inner.label(new)
        if ((t//2)*self.q+x)*self.q+y != target:
            raise ArithmeticError("Wrong terminal color.")


def construct(n):
    if n == 21:
        return Nested(Table(3, (0, 1, 0, 2, 4, 6)))
    if n == 74:
        return Nested(Table(5, SMALL))
    if n == 1064:
        return Nested(Table(9, COMPACT))
    if n == 16551:
        return Nested(Table(13, tuple(wide_columns())))
    return Nested(construct({276: 21, 4169: 74, 65811: 276, 1049639: 1064}[n]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, default=1064,
                        choices=[21, 74, 276, 1064, 4169, 16551, 65811, 1049639])
    parser.add_argument("--hex", type=lambda x: int(x, 16))
    parser.add_argument("--color", type=lambda x: int(x, 16), default=0)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    code = construct(args.length)
    if code.n != args.length or (1 << code.h)*2 != code.m**2:
        raise ArithmeticError("Length or color count mismatch.")
    print(f"{code.n:,} bits, {code.m:,} core bits, {code.inner.n-1:,} repair bits, "
          f"2^{code.n-code.h} centers per color.")
    for name in ("sphere", "ball"):
        d = code.density(name == "ball")
        print(f"{name} density {d} = {float(d):.9f}")
    if args.hex is not None:
        w = code.witness(args.hex, args.color)
        print(f"Flip zero-based positions {list(positions(args.hex ^ w))} from the right.")
        if args.output:
            args.output.write_text(f"{w:x}\n")
        elif w.bit_length() <= 2048:
            print(f"Center in hex: {w:x}")
    elif args.output:
        parser.error("--output needs --hex.")
    if args.check:
        code.check()


if __name__ == "__main__":
    main()
