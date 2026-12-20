"""Frozen v43 transfer test. Run with NumPy and SciPy."""
import numpy as np
from lorenz43 import trajectory, observe, score, DT
from crosscheck43 import features

N = 48
L = 1601
grid = np.arange(L)


def simulate(initial, rho, sub=4):
    def deriv(s):
        x, y, z = s
        return np.array([10*(y-x), x*(rho-z)-y, x*y-8*z/3])
    h = DT/sub
    s = initial.T.copy()
    rows = []
    for i in range(4000+L):
        if i >= 4000:
            rows.append(s.T)
        for _ in range(sub):
            a = deriv(s)
            b = deriv(s+h*a/2)
            c = deriv(s+h*b/2)
            d = deriv(s+h*c)
            s = s+h*(a+2*b+2*c+d)/6
    return np.stack(rows, axis=1)


def lag(y, k):
    return features(y if k == 2 else y*y)


def train():
    t = trajectory()
    rng = np.random.default_rng(430)
    weights = []
    for k in range(3):
        y = t[:, :, k]+.05*rng.standard_normal(t.shape[:2])
        f = lag(y[:16], k)
        weights.append(f.mean(axis=0)/(f*f).mean(axis=0))
    return weights


def margins(y, k, w):
    both = np.concatenate((y, y[:, ::-1]))
    _, rate = observe(both, k)
    fw, rv = np.split(score(both[:, :-600], rate[:, :-600]), 2)
    a, b = np.split(lag(both, k)@w, 2)
    if not np.allclose(a, -b, atol=1e-8, rtol=1e-9):
        raise AssertionError('lag reversal')
    return np.array([a, rv-fw])


def run():
    weights = train()
    rng = np.random.default_rng(440)
    starts = rng.uniform([-15,-20,5], [15,20,45], (N,3))
    noise = rng.normal(size=(N,L,3))
    base = simulate(starts, 28)
    # Check solver on a short segment after burn-in separately from chaotic drift.
    from scipy.integrate import solve_ivp
    ref = solve_ivp(lambda t,s: [10*(s[1]-s[0]), s[0]*(28-s[2])-s[1],
                    s[0]*s[1]-8*s[2]/3], [0,1], base[0,0], method='DOP853',
                    rtol=1e-12, atol=1e-14, t_eval=grid[:201]*DT)
    err = np.max(abs(ref.y.T-base[0,:201]))
    print('one-unit solver max error', err)
    if not err < 1e-4:
        raise AssertionError(err)
    print('correct of 48, lag/model in x y z order')
    for label, t, stride, sd in [
        ('new',base,1,.05), ('rho40',simulate(starts,40),1,.05),
        ('sparse',base,40,.05), ('high',base,1,2.),
        ('varying',base,1,np.where((grid<400)|(grid>1200),.05,2.)[None,:,None]),
        ('combined',base,40,2.), ('rho12',simulate(starts,12),1,.05),
        ('noise',np.zeros_like(base),1,2.)]:
        readings = (t+noise*sd)[:, ::stride]
        counts = []
        for k in range(3):
            y = np.array([np.interp(grid, grid[::stride], row) for row in readings[:,:,k]])
            m = margins(y, k, weights[k])
            if not np.isfinite(m).all() or (m==0).any():
                raise AssertionError(label)
            counts.append('/'.join(map(str,(m>0).sum(axis=1))))
        print(label, *counts)


if __name__ == '__main__':
    run()
