"""Reproduce the exact dyadic interval certificate for ten percent excess.

Run without arguments to regenerate the witnesses in memory, check every
endpoint and compare the emitted text with Astra/TenTable.lean. The search
space was chosen for convenience. A gap does not establish impossibility.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from math import isqrt
from pathlib import Path

EXPONENT = 162
MAX_PRIME = 1 << 15


def primes(bound):
    table = bytearray(b"\1")*(bound+1)
    table[0] = table[1] = 0
    for i in range(2, isqrt(bound)+1):
        if table[i]:
            table[i*i::i] = bytes((bound-i*i)//i+1)
    return [i for i in range(2, bound+1) if table[i]]


def extensions(width, colors, primes_list, max_size):
    # A heuristic filter to keep the loss per alphabet change small.
    lower = max(2, 9534*width//10000)
    start, stop = bisect_left(primes_list, lower), bisect_right(primes_list, colors)
    for prime in primes_list[start:stop]:
        degree, size = 2, prime**2
        while size <= max_size:
            new = 1+(width-1)*((size-1)//(prime-1))
            if 10*new**2 >= 11*size**2:
                break
            yield new, size, prime, degree
            degree += 1
            size *= prime


def intermediate(width, colors, path, primes_list):
    yield width, colors, path
    if colors**2 > 2*MAX_PRIME:
        return
    for new, size, prime, degree in extensions(width, colors, primes_list, MAX_PRIME):
        for v in range((MAX_PRIME//size).bit_length()):
            yield from intermediate(new << v, size << v, (*path, prime, degree, v), primes_list)


def palettes(exponent):
    pool = primes(MAX_PRIME)
    for u in range(3, MAX_PRIME.bit_length()):
        for width, colors, path in intermediate(2**u, 2**u, (u,), pool):
            for new, size, q, s in extensions(width, colors, pool, 2**(exponent-16)):
                if new.bit_length() <= exponent-18:
                    yield new, size, (*path, q, s)


def candidates(exponent):
    for w, t, path in palettes(exponent):
        for j in range(min(17, (exponent-w.bit_length()-4)//4+1), 3, -1):
            base = 2**(2*j+2)
            m = base+3*2**j
            if t < m:
                continue
            cost = m*w
            power = exponent-cost.bit_length()
            if power+1 < m.bit_length():
                continue
            if 10*cost**2 > 11*(base*t)**2:
                break
            for v in (power+1, power):
                if v < m.bit_length():
                    continue
                left, price = cost << v, base*t << v
                right = isqrt(11*price**2//10)
                if right >= 2**exponent and left <= 2**(exponent+1):
                    yield left, right, j, *path, v
            if power >= m.bit_length():
                break


def chain(exponent):
    intervals = sorted(candidates(exponent), reverse=True)
    reach = 2**exponent
    chosen = []
    while reach < 2**(exponent+1):
        best = (0, 0)
        while intervals and intervals[-1][0] <= reach:
            row = intervals.pop()
            if row[1] > best[1]:
                best = row
        if best[1] <= reach:
            raise ValueError(f"No interval found at {reach}.")
        reach = best[1]
        chosen.append(best)
    return chosen


def recipe(parts):
    j, u, *rest = parts
    v = rest.pop()
    steps = []
    x = 0
    while rest:
        q, s, *rest = rest
        steps.append([x, q, s])
        if rest:
            x = rest.pop(0)
    return dict(j=j, u=u, steps=steps, v=v)


def audit(row):
    # Independently recompute the constraints by trial division and geometric sums.
    u, j, v = row["u"], row["j"], row["v"]
    w = t = 2**u
    for x, q, s in row["steps"]:
        if q < 2 or any(q % d == 0 for d in range(2, isqrt(q)+1)):
            raise ValueError(f"Composite alphabet {q}.")
        if not (x >= 0 and s >= 1 and q <= t*2**x):
            raise ValueError("Invalid alphabet change.")
        w = 1+(w*2**x-1)*sum(q**d for d in range(s))
        t = q**s
    base = 2**(2*j+2)
    m = base+3*2**j
    if not (u > 0 and v > 0 and m <= min(t, 2**v)):
        raise ValueError("Insufficient independent directions.")
    if not (0 < m*w*2**v <= row["a"] < row["b"] and
            10*row["b"]**2 <= 11*(base*t*2**v)**2):
        raise ValueError("Invalid interval endpoint or cost.")
    return m, w, t


def certificate(exponent):
    chosen = chain(exponent)
    rows = []
    for i, (left, right, *params) in enumerate(chosen):
        a = 2**exponent if i == 0 else left
        b = 2**(exponent+1) if i+1 == len(chosen) else chosen[i+1][0]
        if not (left <= a < b <= right):
            raise ValueError("Gap in the interval chain.")
        row = dict(a=a, b=b, **recipe(params))
        audit(row)
        rows.append(row)
    return rows

def emit(rows):
    out = ["""module

public import Astra.Palette
import Mathlib.Tactic.NormNum.Prime

/-!
# An effective uniform ten percent guarantee

The witnesses below cover one dyadic interval. All dilations are
included by the universally quantified scaling parameter in TenPiece.
The search is external. Lean checks the prime, size, price and endpoint
conditions in every interval.

Generated by supplements/hamming/intervals.py.
-/
@[expose] public section

namespace Astra.Hamming
noncomputable section

namespace TenTable
"""]
    for i,rec in enumerate(rows):
        j,u,v=rec['j'],rec['u'],rec['v']
        out.append(f"theorem piece{i} : TenPiece {rec['a']} {rec['b']} := by")
        out.append(f"  have start := dyadicPalette {u} (by decide)")
        for x,q,s in rec['steps']:
            out.append(f"  have start := start.extend (v:={x}) (q:={q}) (s:={s}) (by decide +kernel)")
            out.append(f"    (by norm_num) (by decide) (by decide +kernel)")
        out.append(f"  exact start.interval (v:={v}) (j:={j}) (by decide) (by decide +kernel)")
        out.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n")
    return '\n'.join(out)

def generate(rows,ex=EXPONENT):
    text = emit(rows)
    for i in range(0,len(rows),6):
        part=rows[i:i+6]
        text+=f"\ntheorem part{i} : TenPiece {part[0]['a']} {part[-1]['b']} :=\n  "
        text+=f"piece{i}"+''.join(f" |>.link piece{j}" for j in range(i+1,i+len(part)))+"\n"
    text+=f"\ntheorem full : TenPiece (2^{ex}) (2^{ex+1}) :=\n  part0"+''.join(f" |>.link part{j}" for j in range(6,len(rows),6))+"\n"
    text+=f'''
end TenTable

/-- All lengths, both minimum densities. The starting length is sufficient. -/
theorem tenPercentAll {{n : ℕ}} (h : 2^{ex} ≤ n) :
    exactDensity 2 n ≤ 11/10 ∧ ballDensity 2 n ≤ 11/10 :=
  TenTable.full.all h

end
end Astra.Hamming
'''
    return text

def explain(rows, n):
    if n < 2**EXPONENT:
        raise ValueError(f"The uniform guarantee starts at 2^{EXPONENT}.")
    k = n.bit_length()-1-EXPONENT
    row = next(r for r in rows if r["a"] << k <= n < r["b"] << k)
    m, w, t = audit(row)
    scale = 2**(row["v"]+k)
    p = 2**(2*row["j"]+2)*t*scale
    print(f"Seed j = {row['j']}, binary exponent {row['u']}, scale 2^{row['v']+k}.")
    for x, q, s in row["steps"]:
        print(f"Multiply width by 2^{x} and project to {q}^{s} colors.")
    print(f"Use {m} blocks of {w*scale} bits and {n-m*w*scale} padding bits.")
    print(f"Exact bound {n*(n-1)}/{p**2}, ball bound {n*n+n+2}/{p**2}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the Lean source.")
    parser.add_argument("--length", type=int, help="Find a recipe at the given length.")
    args = parser.parse_args()
    rows = certificate(EXPONENT)
    file = Path(__file__).resolve().parents[2] / "Astra" / "TenTable.lean"
    source = generate(rows)
    if args.write:
        file.write_text(source)
    if file.read_text() != source:
        raise ValueError("Existing Lean certificate differs from the generated one.")
    print(f"Checked {len(rows)} intervals from 2^{EXPONENT} to 2^{EXPONENT+1}.")
    if args.length is not None:
        explain(rows, args.length)


if __name__ == "__main__":
    main()
