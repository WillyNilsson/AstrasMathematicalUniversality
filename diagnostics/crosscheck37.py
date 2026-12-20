"""Independent optional calculation. Requires SymPy."""
from sympy import Matrix, ZZ, prod, sqrt, simplify
from sympy.matrices.normalforms import smith_normal_form

# Cartesian product using a Kronecker sum, independently of the row recurrence.
from sympy import eye, kronecker_product

path = Matrix([[1,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,1]])
lap = kronecker_product(path, eye(4))+kronecker_product(eye(4), path)
reduced = lap[:-1, :-1]
smith = smith_normal_form(reduced, domain=ZZ)
factors = [abs(int(x)) for x in smith.diagonal() if abs(x) > 1]
spec = (0, 2-sqrt(2), 2, 2+sqrt(2))
trees = simplify(prod(x+y for x in spec for y in spec if x != 0 or y != 0)/16)
if factors != [4, 112, 224] or prod(factors) != trees or trees != 100352:
    raise AssertionError((factors, trees))
print('Independent Smith factors and spectral tree count:', factors, trees)
