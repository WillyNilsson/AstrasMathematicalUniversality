"""Compute exact floor(log2 N) for three sufficient covering lengths.

N itself would usually be far too large to store. All inequality tests,
including the choice of u for a decimal or rational excess, use integers.
"""

from argparse import ArgumentParser
from fractions import Fraction


def accuracy_parameter(r, excess):
    if r < 1 or excess <= 0:
        raise ValueError("The radius and fractional excess must be positive.")
    p, d = excess.numerator, excess.denominator
    b = 2*r + 1

    def sufficient(u):
        return d*(u+4)**b <= (d+p)*u**b

    low, high = 0, 1
    while not sufficient(high):
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if sufficient(mid):
            high = mid
        else:
            low = mid
    return high


def floor_log2(small, factor, power):
    """Floor logarithm of small + factor*2^power, with positive factor."""
    if small < 0 or factor <= 0 or power < 0:
        raise ValueError("Need nonnegative offset and exponent, and a positive factor.")
    if small.bit_length() <= power:
        return power + factor.bit_length() - 1
    return (small + (factor << power)).bit_length() - 1


def cutoffs(r, u):
    if r < 1 or u < 1:
        raise ValueError("r and u must be positive.")
    a = u*(8*u*r)**r
    slack = 2**(r+1)*2**r*4
    z = (2*a*u**2*slack+3*a+(r+1)+1).bit_length()
    q = 2**z
    blocks = 1+4*a+2*q+2*r+(u+1)*r+4*a*u*slack**2*(r+1)**2*q
    offset = 2*u*r
    height = 2*((q*blocks)**(r+1)//q)
    yield "v1", q, blocks, floor_log2(offset, 2*blocks, z*height)
    height = 2*((2*blocks)**(r+1)//q)
    yield "two scales", q, blocks, floor_log2(offset, 8*blocks**2, 2*z*height)
    if r >= 2:
        factor = 3*(8*r)**r+r+2+20*(8*r*r+(r+1))
        z = (factor*u**(r+1)).bit_length()
        q = 2**z
        blocks = 4*u*(4+(r+1)*r)*q
        height = 2*((2*blocks)**(r+1)//q)
        yield "greedy", q, blocks, floor_log2(offset, 8*blocks**2, 2*z*height)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=int, default=2)
    parser.add_argument("--excess", type=Fraction, default=Fraction(1, 10),
                        help="Positive fraction, e.g. 0.1 or 1/10 for ten percent")
    args = parser.parse_args()
    if args.radius < 1 or args.excess <= 0:
        parser.error("Provide a positive integer radius and a positive excess.")
    u = accuracy_parameter(args.radius, args.excess)
    print(f"Radius {args.radius}, excess {args.excess}, smallest sufficient u = {u}")
    for method, q, blocks, exponent in cutoffs(args.radius, u):
        print(f"{method:10s}   q = {q}   D = {blocks}")
        print(f"             floor(log2 N) = {exponent}")
    print("Sufficient lengths only. These estimates give no lower bound on the true onset.")


if __name__ == "__main__":
    main()
