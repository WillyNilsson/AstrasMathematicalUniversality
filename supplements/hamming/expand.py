"""Implicit distance-two covering and witness lookup, using two finite-field coordinates.

Example: python3 expand.py --base 14 --width 8 --hex a87f1234567890
The least significant bit is column zero. With --short the all-zero
column at index zero is removed, so a witness is at distance one or two.
"""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb

from design import DATA
from emit import witness_table


class Field:
    """Binary field in a polynomial basis. Verify the full cycle at construction."""

    POLY = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011,
            7: 0b10000011, 8: 0x11D, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053}

    def __init__(self, q):
        self.q = q
        self.v = q.bit_length() - 1
        if self.v not in self.POLY or (1 << self.v) != q:
            raise ValueError("This implementation accepts powers of 2 from 4 through 4096.")
        self.logs = [-1] * q
        self.powers = []
        x = 1
        for i in range(q-1):
            if self.logs[x] != -1 or x == 0:
                raise ValueError("The chosen field polynomial has a short cycle.")
            self.logs[x] = i
            self.powers.append(x)
            x <<= 1
            if x >= q:
                x ^= self.POLY[self.v]
        if x != 1:
            raise ValueError("Invalid generator cycle.")

    def mul(self, x, y):
        return 0 if not x or not y else self.powers[(self.logs[x]+self.logs[y]) % (self.q-1)]

    def div(self, x, y):
        if not y:
            raise ZeroDivisionError
        return 0 if not x else self.powers[(self.logs[x]-self.logs[y]) % (self.q-1)]


class Expanded:
    """The center condition is that the syndrome belongs to the target set."""

    def __init__(self, base=14, width=8, short=False, padding=0):
        self.row = DATA[base]
        self.width = width
        self.short = int(short)
        self.field = Field(width)
        self.bits = self.field.v
        self.colors = self.row["colors"]
        if max(self.colors) > width:
            raise ValueError(f"Width must be at least {max(self.colors)}.")
        if padding < 0:
            raise ValueError("Padding must be nonnegative.")
        self.n = base*width-self.short+padding
        self.d = self.row["d"] + 2*self.bits
        self.targets = {t << (2*self.bits) for t in self.row["targets"]}
        self.pairs = witness_table(self.row)
        if self._raw_column(0) != 0:
            raise ValueError("The removed column must be zero.")
        # Full rank makes the unshifted target fiber count exact.
        pivots = {}
        for i in range(self.short, base*width):
            z = self._raw_column(i)
            while z:
                j = z.bit_length()-1
                if j not in pivots:
                    pivots[j] = z
                    break
                z ^= pivots[j]
        if len(pivots) != self.d:
            raise ValueError("The check matrix does not have the expected rank.")
        self.size = len(self.targets) << (self.n-self.d)

    def _raw_column(self, i):
        a, x = divmod(i, self.width)
        if a >= self.row["n"]:
            return 0
        # The color width denotes the vertical direction (the point at infinity).
        b = self.colors[a]
        u, v = (0, x) if b == self.width else (x, self.field.mul(x, b))
        return (self.row["columns"][a] << (2*self.bits)) | (u << self.bits) | v

    def syndrome(self, word):
        if word < 0 or word.bit_length() > self.n:
            raise ValueError("Input outside the requested cube")
        z = 0
        while word:
            low = word & -word
            z ^= self._raw_column(low.bit_length()-1 + self.short)
            word ^= low
        return z

    def locate(self, syndrome):
        """Return a bit mask such that XOR with it takes the word to a center."""
        if syndrome < 0 or syndrome.bit_length() > self.d:
            raise ValueError("Invalid syndrome.")
        g, u, v = (syndrome >> (2*self.bits),
                   (syndrome >> self.bits) & (self.width-1), syndrome & (self.width-1))
        _, i, j = self.pairs[g]
        a, b = self.colors[i], self.colors[j]
        f = self.field
        if a == self.width:
            x, y = v ^ f.mul(b, u), u
        elif b == self.width:
            x, y = u, v ^ f.mul(a, u)
        else:
            x = f.div(v ^ f.mul(b, u), a ^ b)
            y = u ^ x
        mask = (1 << (i*self.width+x)) | (1 << (j*self.width+y))
        return mask >> self.short

    def witness(self, word):
        return word ^ self.locate(self.syndrome(word))

    def contains(self, word):
        return self.syndrome(word) in self.targets

    def density(self):
        volume = comb(self.n, 2)
        if self.short:
            volume += self.n + 1
        return Fraction(volume * len(self.targets), 1 << self.d)

    def check(self):
        """Exhaustively check every syndrome, without enumerating the cube."""
        weights = {1, 2} if self.short else {2}
        for z in range(1 << self.d):
            mask = self.locate(z)
            if mask.bit_count() not in weights or z ^ self.syndrome(mask) not in self.targets:
                raise AssertionError(("Invalid scaled witness", z))
        return 1 << self.d


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, choices=sorted(DATA), default=14)
    parser.add_argument("--width", type=int, default=8, help="A power of two, 4 to 4096")
    parser.add_argument("--short", action="store_true", help="Remove a zero column")
    parser.add_argument("--padding", type=int, default=0, help="Extra untested bits at the high end")
    parser.add_argument("--hex", type=lambda x: int(x, 16), default=0, help="An input in hexadecimal")
    parser.add_argument("--check", action="store_true", help="Check all syndromes, O(2^d) calls")
    args = parser.parse_args()
    try:
        code = Expanded(args.base, args.width, args.short, args.padding)
        x = args.hex
        y = code.witness(x)
    except ValueError as exc:
        parser.error(str(exc))
    if not code.contains(y) or (x ^ y).bit_count() not in ({1, 2} if args.short else {2}):
        raise AssertionError("Invalid witness")
    print(f"{code.n} bits, {len(code.targets)} * 2^{code.n-code.d} centers, density {code.density()}"
          f" = {float(code.density()):.6f}")
    print(f"Input  {x:x}\nCenter {y:x}\nMask   {x ^ y:x}")
    print("Flipped bit indices from the right", [i for i in range((x ^ y).bit_length())
                                                    if ((x ^ y) >> i) & 1])
    if args.check:
        print("Verified", code.check(), "syndromes.")


if __name__ == "__main__":
    main()
