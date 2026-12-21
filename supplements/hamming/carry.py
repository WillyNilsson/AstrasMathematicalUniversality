"""Generate and inspect the radius-two 10% interval certificates.

Every candidate starts with a binary Hamming coloring. A projection
changes the first component and copies the second intact. The finite
search is heuristic. The Lean proof checks all witnesses, inequalities,
and the coverage of the infinite tail independently of the search.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from heapq import heappop, heappush
from math import isqrt
from pathlib import Path

from intervals import primes

START = 12914563239
REPEAT = 140567746816
SEEDS = {
    4: (1064, "smaller1064.2"),
    5: (4169, "nested4169.2"),
    6: (16551, "nested16551.2"),
    7: (65811, "nested65811.2"),
    8: (262911, "(recursiveColors 8).2"),
}


def powers(limit, max_prime):
    """Triples (order, prime, exponent) for the finite fields in the search."""
    result = []
    for p in primes(min(limit, max_prime)):
        q, a = p, 1
        while q <= limit:
            result.append((q, p, a))
            q *= p
            a += 1
    return sorted(result)


def projections(cap):
    fields = [r for r in powers(isqrt(cap)+2, 1 << 16) if r[0] >= 20 and r[1] != 2]

    def extend(w, t, path, depth):
        if not depth:
            return
        for q, p, a in fields:
            if q > t or (w-1)*(q+1)+1 > cap:
                break
            g = t//q
            degree = 2
            size = q*q
            while True:
                width = 1+(w-1)*((size-1)//(q-1))
                if width > cap or 10*width**2 >= 11*(size*g)**2:
                    break
                step = (p, a, degree, g)
                yield width, size*g, path+((*step, 0),)
                if depth > 1:
                    for shift in range((cap//width).bit_length()):
                        yield from extend(width << shift, (size*g) << shift,
                                          path+((*step, shift),), depth-1)
                degree += 1
                size *= q

    for b in range(5, cap.bit_length()):
        yield 1 << b, 1 << b, (b,)
        yield from extend(1 << b, 1 << b, (b,), 2)


def options():
    """Generate two separate sets of witnesses for the head and the tail."""
    cap = 2*REPEAT//SEEDS[4][0]
    small = powers(cap, 1 << 16)
    large = powers(1 << 20, 1 << 20)
    head, tail = [], []
    for w, t, path in projections(cap):
        for j, (m, _) in SEEDS.items():
            base = 1 << (2*j+2)
            if 10*(m*w)**2 >= 11*(base*t)**2:
                continue
            for v in range((2*REPEAT//(m*w)).bit_length()):
                start = m*w << v
                colors = t << v
                if colors < m:
                    continue
                for pool, u, rows in ((small, 0, head), (large, 0, head),
                                      (small, (m-1).bit_length(), tail)):
                    target = colors >> u
                    if rows is head and (start >= REPEAT or 2*start < START):
                        continue
                    if pool is large and target > 1 << 20:
                        continue
                    if target < m:
                        continue
                    stop = bisect_right(pool, (target, 1 << 40))
                    if not stop:
                        continue
                    order, p, d = pool[stop-1]
                    if order < m:
                        continue
                    hi = isqrt(11*(base*(order << u))**2//10)
                    if hi > start:
                        rows.append((start, hi, j, v, path, (p, d, u)))
    return head, tail


def chain(choices, start, stop):
    """Prefer short proofs with small primality checks. Costs only guide the search."""
    heap = [(0, -start, -1)]
    history = []
    for row in sorted(choices):
        a, b, _, _, path, (p, _, _) = row
        if b <= start or a >= stop:
            continue
        while heap and -heap[0][1] < a:
            heappop(heap)
        if not heap:
            raise ValueError(f"Uncovered length before {a}")
        cost, _, parent = heap[0]
        cost += 150 + isqrt(p)//4 + sum(10+isqrt(q)//4 for q, *_ in path[1:])
        heappush(heap, (cost, -b, len(history)))
        history.append((row, parent))
    while heap and -heap[0][1] < stop:
        heappop(heap)
    if not heap:
        raise ValueError(f"Certificate fails to reach {stop}")
    _, _, idx = heap[0]
    result = []
    while idx != -1:
        row, idx = history[idx]
        result.append(row)
    result.reverse()
    left = start
    for i, (a, b, j, v, path, final) in enumerate(result):
        right = min(stop, b)
        if not a <= left < right:
            raise ValueError("Invalid chain")
        result[i] = left, right, j, v, path, final
        left = right
    if left != stop:
        raise ValueError("Incorrect terminal endpoint")
    return result


def prime(p):
    return p >= 2 and all(p % m for m in range(2, isqrt(p)+1))


def audit(row, repeating):
    lo, hi, j, v, path, (p, d, u) = row
    m = SEEDS[j][0]
    w = t = 1 << path[0]
    for base, a, s, g, scale in path[1:]:
        q = base**a
        if not (prime(base) and a > 0 and s > 0 and g > 0 and q*g <= t):
            raise ValueError(f"Invalid expansion {row}")
        w = (1+(w-1)*((q**s-1)//(q-1))) << scale
        t = q**s*g << scale
    if not (prime(p) and d > 0 and m <= p**d and repeating == (u > 0)):
        raise ValueError(f"Invalid field {row}")
    if repeating and 1 << u < m:
        raise ValueError(f"Insufficient slopes {row}")
    field = p**d << u
    denominator = field << (2*j+2)
    if not (field <= t << v and (m*w << v) <= lo < hi and 10*hi**2 <= 11*denominator**2):
        raise ValueError(f"Insufficient size or price {row}")
    return m, w << v, denominator


def certificate():
    first, later = options()
    head = chain(first, START, REPEAT)
    tail = chain(later, REPEAT, 2*REPEAT)
    for row in head:
        audit(row, False)
    for row in tail:
        audit(row, True)
    return head, tail


def segment(rows, repeating):
    name = "tail" if repeating else "head"
    typ = "TenDilation" if repeating else "TenRange"
    out = []
    for i, (a, b, j, v, path, (p, d, u)) in enumerate(rows):
        out.append(f"theorem {name}{i} : {typ} {a} {b} := by")
        out.append(f"  have src := binarySupply {path[0]}")
        for q, e, s, g, scale in path[1:]:
            out.append(f"  have src := src.byPower (p:={q}) (a:={e}) (s:={s}) (g:={g})")
            out.append("    (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide)")
            out.append("    (by decide +kernel)")
            if scale:
                out.append(f"  have src := src.scale {scale}")
        seed = f"(seedSize (j:={j}) {SEEDS[j][1]})"
        if repeating:
            out.append(f"  exact src.dilate (v:={v}) (p:={p}) (s:={d}) (u:={u}) {seed}")
            out.append("    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)")
        else:
            out.append(f"  exact src.direct (v:={v}) (p:={p}) (s:={d}) {seed}")
            out.append("    (by norm_num) (by decide) (by decide +kernel)")
        out.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        out.append("    (by decide +kernel)\n")
    for i in range(0, len(rows), 8):
        part = rows[i:i+8]
        out.append(f"theorem {name}Part{i} : {typ} {part[0][0]} {part[-1][1]} :=")
        out.append(f"  {name}{i}" + ''.join(f" |>.link {name}{t}" for t in range(i+1, i+len(part)))+"\n")
    out.append(f"theorem {name}Full : {typ} {rows[0][0]} {rows[-1][1]} :=")
    out.append(f"  {name}Part0")
    for i in range(8, len(rows), 8):
        out.append(f"    |>.link {name}Part{i}")
    return '\n'.join(out)


def generate(head, tail):
    return f"""module

public import Astra.CarryPrice
public import Astra.SeedRepair
import Mathlib.Tactic.NormNum.Prime

/-!
# An interval certificate for a ten-percent excess at radius two

The first {len(head)} intervals use a single final field. The next {len(tail)}
use two fields and persist under every dyadic dilation.

Generated by supplements/hamming/carry.py.
-/
@[expose] public section

namespace Astra.Hamming
noncomputable section

namespace CarryTable

{segment(head, False)}

{segment(tail, True)}

end CarryTable

/-- A partition seen in every exact two-sphere, with the larger ball normalization. -/
theorem partitionTenPercent {{n : ℕ}} (h : {START} ≤ n) :
    ∃ (Y : Type) (_ : Fintype Y), TwoColors n Y ∧ 10*volume n 2 ≤ 11*Fintype.card Y :=
  CarryTable.headFull.finish CarryTable.tailFull (by decide) h

/-- A sufficient cutoff, using the same code for the two upper bounds. -/
theorem tenPercentCarry {{n : ℕ}} (h : {START} ≤ n) :
    exactDensity 2 n ≤ 11/10 ∧ ballDensity 2 n ≤ 11/10 :=
  TenPartition.prices (partitionTenPercent h)

end
end Astra.Hamming
"""


def explain(head, tail, n):
    if n < START:
        raise ValueError(f"This table starts at {START}.")
    k = (n//REPEAT).bit_length()-1 if n >= REPEAT else 0
    rows = tail if n >= REPEAT else head
    row = next(r for r in rows if r[0] << k <= n < r[1] << k)
    _, _, j, v, path, (p, d, u) = row
    m, width, den = audit(row, n >= REPEAT)
    width <<= k
    den <<= k
    print(f"Seed length {m}, core {1 << (2*j+2)}. Start with {1 << path[0]} binary colors.")
    for base, a, s, g, scale in path[1:]:
        q = base**a
        print(f"Use {q} × {g} input symbols. Expand the first component to {q**s} values.")
        if scale:
            print(f"Multiply width and number of colors by {1 << scale}.")
    print(f"Multiply width and number of colors by {1 << (v+k)}.")
    fields = f"{p**d} and {1 << (u+k)}" if u else str(p**d)
    print(f"Final field orders {fields}.")
    print(f"Use {m} blocks of {width} bits and {n-m*width} padding bits.")
    print(f"Exact bound {n*(n-1)}/{den**2}, ball bound {n*n+n+2}/{den**2}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    file = Path(__file__).resolve().parents[2] / "Astra" / "CarryTable.lean"
    head, tail = certificate()
    expected = generate(head, tail)
    if args.write:
        file.write_text(expected)
    if file.read_text() != expected:
        raise ValueError("The Lean table differs from the generated witnesses.")
    print(f"Checked {len(head)} bounded and {len(tail)} dilatable intervals from {START}.")
    if args.length is not None:
        explain(head, tail, args.length)


if __name__ == "__main__":
    main()
