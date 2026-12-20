"""One-channel Lorenz benchmark. Requires NumPy and SciPy."""
import numpy as np
from scipy.integrate import solve_ivp

DT = .005
BETA = 8/3
STEPS = 1600
COUNT = 32


def rhs(t, state):
    x, y, z = state
    return (10*(y-x), x*(28-z)-y, x*y-BETA*z)


def trajectory():
    # 32 contiguous 8-unit windows after burn-in. Restart at shared endpoints.
    initial = np.array([1., 1., 1.])
    opts = dict(method='DOP853', rtol=2e-12, atol=2e-14)
    start = solve_ivp(rhs, (0, 20), initial, **opts).y[:, -1]
    result = []
    for _ in range(COUNT):
        seg = solve_ivp(rhs, (0, STEPS*DT), start,
                        t_eval=np.arange(STEPS+1)*DT, **opts)
        if not seg.success:
            raise AssertionError(seg.message)
        result.append(seg.y.T)
        start = seg.y[:, -1]
    return np.array(result)


def drive(q, state, channel):
    if channel == 0:
        y, z = state
        return np.array([q*(28-z)-y, q*y-BETA*z])
    if channel == 1:
        x, z = state
        return np.array([10*(q-x), x*q-BETA*z])
    # State variables U-20z, V-56z+z^2, P, with U=x^2, V=y^2, P=xy.
    a, b, p = state
    u, v = a+20*q, b+56*q-q*q
    return np.array([20*(BETA*q-u), 2*((28-q)*BETA*q-v),
                     10*v+(28-q)*u-11*p])


def observe(data, channel):
    # Rows are separate recordings. No access to hidden coordinates.
    state = np.zeros((2+int(channel == 2), len(data)))
    history = [state]
    for lo, hi in zip(data.T[:-1], data.T[1:]):
        mid = (lo+hi)/2
        k1 = drive(lo, state, channel)
        k2 = drive(mid, state+DT*k1/2, channel)
        k3 = drive(mid, state+DT*k2/2, channel)
        k4 = drive(hi, state+DT*k3, channel)
        state = state + DT/6*(k1+2*k2+2*k3+k4)
        history.append(state)
    q = data
    h = np.stack(history, axis=-1)
    if channel == 0:
        y, z = h
        return np.stack((y, z), axis=-1), 10*(y-q)
    if channel == 1:
        x, z = h
        return np.stack((x, z), axis=-1), x*(28-z)-q
    a, b, p = h
    return np.stack((a+20*q, b+56*q-q*q, p), axis=-1), p-BETA*q


def score(y, rate):
    # Forty nonoverlapping 0.05-unit increments over the last two units.
    residual = np.diff(y[:, -401::10], axis=1)
    mid = (rate[:, -401:-1]+rate[:, -400:])/2
    return np.sqrt(np.mean((residual-DT*mid.reshape(len(y), 40, 10).sum(axis=2))**2, axis=1))


def errors(truth, predicted, channel):
    # A true state and its sign partner carry equal weight for z-only tests.
    if channel < 2:
        target = np.delete(truth, channel, axis=2)
        return np.sqrt(np.mean((predicted[:, -401:]-target[:, -401:])**2))
    x, y = truth[:, -401:, :2].transpose(2, 0, 1)
    u, v, p = predicted[:, -401:].transpose(2, 0, 1)
    # Closest PSD rank-one estimate from the top eigenpair.
    mat = np.stack([u, p, p, v], axis=-1).reshape(*u.shape, 2, 2)
    eig, vec = np.linalg.eigh(mat)
    estimate = np.sqrt(np.maximum(0, eig[..., -1:]))*vec[..., :, 1]
    true = np.stack([x, y], axis=-1)
    mse = np.minimum(np.sum((estimate-true)**2, axis=-1),
                     np.sum((estimate+true)**2, axis=-1))/2
    return np.sqrt(np.mean(mse))


def evaluate(truth, sigma):
    rng = np.random.default_rng(430)
    print('Noise SD', sigma)
    for channel in range(3):
        data = truth[:, :, channel]+sigma*rng.standard_normal(truth.shape[:2])
        paired = np.concatenate((data, data[:, ::-1]))
        pred, rate = observe(paired, channel)
        f, r = np.split(score(paired, rate), 2)
        # One blinded orientation per window, 16 each. Same scoring on each input.
        reverse = np.random.default_rng(431).permutation(COUNT) < COUNT//2
        presented, other = np.where(reverse, r, f), np.where(reverse, f, r)
        good = np.sum((presented > other) == reverse)
        error = errors(truth, pred[:COUNT], channel)
        print('xyz'[channel], 'correct', good, 'of', COUNT, 'median residuals', np.median(f),
              np.median(r), 'hidden RMSE (z up to sign)', error)
        if not np.all(np.isfinite([*r, *f, error])) or np.any(f == r):
            raise AssertionError('nonfinite or tied comparison')
        if sigma <= .05 and (good < 24 or error > 1):
            raise AssertionError('low-noise sanity failure')


if __name__ == '__main__':
    truth = trajectory()
    for sigma in (0, .05, .5, 2.):
        evaluate(truth, sigma)
    print('Exact z-only signed RMSE floor for equal sign prior:',
          np.sqrt(np.mean(truth[:, -401:, :2]**2)))
