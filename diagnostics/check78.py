"""Test the timing inequality using rational projection and cell counts."""
from fractions import Fraction as F
if __package__:
    from .recovery78 import trees,trace
else:
    from recovery78 import trees,trace


def counts(part,w):
    result = F(0)
    for cell in part:
        n = len(cell)
        mult = [sum(x//2==j for x in cell) for j in range(4)]
        z = n-2*sum(x%2 for x in cell)
        result += (w*z*z+4*sum(c*c for c in mult)-n*n)/(8*n)
    return result


def check78(verbose=False):
    histories = list(trees())
    if len(set(histories))!=315:
        raise AssertionError('history count')
    tested = 0
    for w in (F(5,4),F(3,2),F(7,4)):
        first_opt = joint_opt = second_opt = 0
        for a,b in histories:
            x,y = trace(a,w),trace(b,w)
            rho = F(sum((-1)**(v&1) for v in a[0]),4)
            if (x,y)!=(counts(a,w),counts(b,w)):
                raise AssertionError('projection')
            if (w-x)/(w-1)<1-rho*rho or (3-y)/(2-w)<rho*rho:
                raise AssertionError('tradeoff')
            first_opt += x==w
            second_opt += y==3
            joint_opt += x==w and y==3
            tested += 1
        if (first_opt,second_opt,joint_opt)!=(9,3,0):
            raise AssertionError((first_opt,second_opt,joint_opt))
        if verbose:
            print(w,first_opt,second_opt,joint_opt)
    return dict(id='NUM-NEST-078',kind='research',status='passed',cases_checked=tested,
                description='All nested eight-state partitions at three Fisher weights')


if __name__ == '__main__':
    print(check78(True))
