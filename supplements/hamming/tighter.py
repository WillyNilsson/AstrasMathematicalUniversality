"""Scale and relabel palettes for a shorter ten-percent certificate.

The interval search is a finite heuristic. Each resulting integer
witness is checked again by Lean. No part of the proof relies on
the search being exhaustive. Run with Python 3.10 or later.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from functools import lru_cache
from math import isqrt
from pathlib import Path

from intervals import palettes, primes, recipe

# We include a few further projections from narrow ranges near powers
# of 31. These reduce the size of the gap just above a power of two.
START = 135 << 109


def powers():
    yield from palettes(143)
    # First project from 32 to GF(31)^2 or GF(31)^4.
    pool = primes(1 << 24)
    for k in range(3):
        q = 961 << k
        width = 993 << k
        for p in pool[bisect_right(pool, q*985//1000-1):bisect_right(pool, q)]:
            colors = p*p
            w = 1+(width-1)*(p+1)
            if 10*w*w > 11*colors**2:
                continue
            start = bisect_right(pool, max(colors*983//1000, w*9534//10000)-1)
            for r in pool[start:bisect_right(pool, colors)]:
                for s in (3, 4, 5):
                    yield 1+(w-1)*((r**s-1)//(r-1)), r**s, (5,31,2,k,p,2,0,r,s)
    for d in (3, 4):
        for k in range(22-5*d):
            colors = 31**d << k
            w = (1+31*((31**d-1)//30)) << k
            start = bisect_right(pool, colors*984//1000-1)
            for r in pool[start:bisect_right(pool, colors)]:
                for s in range(2, 23//d+1):
                    yield 1+(w-1)*((r**s-1)//(r-1)), r**s, (5,31,d,k,r,s)


def length(j):
    return {4:1064, 7:65811, 9:1049639}.get(j, (1 << (2*j+2))+3*(1 << j)-1)


@lru_cache(maxsize=None)
def final_fields(j):
    # For each possible seed make an ordered list of prices close
    # to the target, with both field orders at least the seed length.
    m = length(j)
    base = 1 << (2*j+2)
    entries = []
    cap = (2*START+base-1)//base
    for p in primes(65537):
        t = p
        d = 1
        while t*m <= cap:
            if t >= m:
                u = (cap//t).bit_length()-1
                while (t << u)*base*2 >= START and 1 << u >= m:
                    entries.append((t << u, p, d, u))
                    u -= 1
            d += 1
            t *= p
    entries.sort()
    return entries


def choices():
    for w, t, path in powers():
        if 10*w*w >= 11*t*t or w > 2*START//1064:
            continue
        for j in range(min(17, ((2*START//w).bit_length()-3)//2), 3, -1):
            m = length(j)
            base = 1 << (2*j+2)
            if m*w > 2*START:
                continue
            if 10*(m*w)**2 > 11*(base*t)**2:
                break
            pool = final_fields(j)
            if not pool:
                continue
            v = (2*START//(w*m)).bit_length()-1
            while v >= 0:
                a = w*m << v
                stop = bisect_right(pool, (t << v, 1 << 30))
                if not stop:
                    break
                x,p,d,u = pool[stop-1]
                hi = isqrt(11*(base*x)**2//10)
                if hi < START:
                    break
                if hi > a:
                    yield a,hi,(j,*path,v),(p,d,u)
                v -= 1
            # Keep two binary scales available near the endpoints.
            if w*m <= START and t << ((2*START//(w*m)).bit_length()-1) >= m*m*16 and j <= 13:
                break


def chain():
    items = sorted(choices(), reverse=True)
    reach = START
    out = []
    while reach < 2*START:
        best = (0,0)
        while items and items[-1][0] <= reach:
            row = items.pop()
            if row[1] > best[1]:
                best = row
        if best[1] <= reach:
            raise ValueError(f"No interval after {reach} ({reach/(1<<116)}).")
        out.append(best)
        reach = best[1]
    return out


def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))


def audit(row):
    # Verify a witness independently of the search and its sieve.
    j, v = row["j"], row["v"]
    base, m = 1 << (2*j+2), length(j)
    w = t = 1 << row["u"]
    if row["u"] <= 0 or v < 0:
        raise ValueError("Invalid binary exponent.")
    for x, q, s in row["steps"]:
        if not (x >= 0 and s >= 1 and prime(q) and q <= t << x):
            raise ValueError("Invalid projective step.")
        w = 1+((w << x)-1)*sum(q**d for d in range(s))
        t = q**s
    p,d,u = row["final"]
    if not (prime(p) and d > 0 and u > 0 and m <= min(p**d, 1 << u)):
        raise ValueError("Insufficient independent directions.")
    value = p**d << u
    if not (value <= t << v and 0 < (m*w << v) <= row["a"] < row["b"] and
            10*row["b"]**2 <= 11*(base*value)**2):
        raise ValueError("Invalid price or interval.")
    return m, w << v, base*value


def certificate():
    chosen = chain()
    rows = []
    for i, (left,right,params,fields) in enumerate(chosen):
        a = START if i == 0 else left
        b = 2*START if i+1 == len(chosen) else chosen[i+1][0]
        if not left <= a < b <= right:
            raise ValueError("Gap between pieces.")
        rec = dict(a=a,b=b,final=fields,**recipe(params))
        audit(rec)
        rows.append(rec)
    return rows


def generate(rows):
    out = ["""module

public import Astra.Reprice
import Mathlib.Tactic.NormNum.Prime

/-!
# Relabeling reduces the uniform ten-percent cutoff

Each piece decomposes into a fixed seed, a color construction and
two independently checked field orders for the final pair of slopes.
The price and the coverage inequalities use integer arithmetic.

Generated by supplements/hamming/tighter.py.
-/
@[expose] public section

namespace Astra.Hamming
noncomputable section

namespace RelabelTable
"""]
    for i,rec in enumerate(rows):
        j,u,v=rec['j'],rec['u'],rec['v']
        p,d,a=rec['final']
        base={4:'smaller1064.1',7:'nested65811.1',9:'nested1049639.1'}.get(j,f"(recursiveColors {j}).1")
        out.append(f"theorem piece{i} : TenPiece {rec['a']} {rec['b']} := by")
        out.append(f"  have start := dyadicPalette {u} (by decide)")
        for x,q,s in rec['steps']:
            out.append(f"  have start := start.extend (v:={x}) (q:={q}) (s:={s}) (by decide +kernel)")
            out.append("    (by norm_num) (by decide) (by decide +kernel)")
        out.append(f"  exact start.cheaper (v:={v}) (p:={p}) (s:={d}) (u:={a}) {base}")
        out.append("    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)")
        out.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        out.append("    (by decide +kernel)\n")
    for i in range(0,len(rows),6):
        part=rows[i:i+6]
        out.append(f"theorem part{i} : TenPiece {part[0]['a']} {part[-1]['b']} :=")
        out.append(f"  piece{i}"+''.join(f" |>.link piece{j}" for j in range(i+1,i+len(part)))+"\n")
    out.append(f"theorem full : TenPiece (135*2^109) (2*(135*2^109)) :=\n  part0")
    for j in range(6,len(rows),6):
        out.append(f"    |>.link part{j}")
    out.append("""
end RelabelTable

/-- A sufficient cutoff, with both metrics normalized separately. -/
theorem tenPercentRelabeled {n : ℕ} (h : 135*2^109 ≤ n) :
    exactDensity 2 n ≤ 11/10 ∧ ballDensity 2 n ≤ 11/10 :=
  RelabelTable.full.cover (by positivity) h

end
end Astra.Hamming
""")
    return '\n'.join(out)


def explain(rows, n):
    if n < START:
        raise ValueError(f"The uniform guarantee from this table starts at {START}.")
    k = (n//START).bit_length()-1
    row = next(r for r in rows if r["a"] << k <= n < r["b"] << k)
    m, w, width = audit(row)
    width <<= k
    p,d,u = row["final"]
    print(f"Seed length {m}, binary exponent {row['u']}.")
    for x, q, s in row["steps"]:
        print(f"Multiply width by 2^{x} and project to {q}^{s} colors.")
    print(f"Multiply width by 2^{row['v']+k} and relabel into fields of orders {p}^{d} and 2^{u+k}.")
    print(f"Use {m} blocks of {w << k} bits and {n-(m*w << k)} padding bits.")
    print(f"Exact bound {n*(n-1)}/{width**2}, ball bound {n*n+n+2}/{width**2}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--length", type=int)
    args = parser.parse_args()
    file = Path(__file__).resolve().parents[2] / "Astra" / "RelabelTable.lean"
    rows = certificate()
    expected = generate(rows)
    if args.write:
        file.write_text(expected)
    if file.read_text() != expected:
        raise ValueError("The Lean table differs from the generated witnesses.")
    print(f"Verified the arithmetic and Lean source of {len(rows)} intervals from {START}.")
    if args.length is not None:
        explain(rows, args.length)


if __name__ == "__main__":
    main()
