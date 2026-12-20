"""Optional Lorenz-63 experiment, Python 3 + NumPy and SciPy."""
from itertools import combinations
import numpy as np
from scipy.integrate import solve_ivp

GRID = np.arange(9)/20
UNIFORM = (0, 2, 4, 6, 8)
TOL = dict(method='DOP853', rtol=2e-12, atol=2e-14)


def vector(t, X):
    x, y, z = X
    return np.array([10*(y-x), x*(28-z)-y, x*y-8*z/3])


def coupled(t, state):
    x, y, z = state[:3]
    J = np.array([[-10, 10, 0], [28-z, -1, -x], [y, x, -8/3]])
    return np.r_[vector(t, state[:3]), (J@state[3:].reshape(3, 3)).ravel()]


def generate():
    # One deterministic orbit, 32 nonoverlapping segments. Restart each short integration.
    orbit = solve_ivp(vector, (0, 32), [1., 1., 1.], t_eval=10+np.arange(32)*.7, **TOL)
    if orbit.y.shape != (3, 32):
        raise AssertionError(orbit.message)
    windows = []
    for initial in orbit.y.T:
        sol = solve_ivp(coupled, (0, .4), np.r_[initial, np.eye(3).ravel()], t_eval=GRID, **TOL)
        if not sol.success:
            raise AssertionError(sol.message)
        windows.append(sol.y.T)
    windows = np.array(windows)
    return windows[:, :, :3], windows[:, :, 3:].reshape(-1, 9, 3, 3)


def predict(F, indices):
    H = F[:, indices].reshape(len(F), -1, 3)
    # Influence matrix for the target state at each time, using unit noise scale.
    B = F @ np.linalg.pinv(H)[:, None]
    return np.linalg.norm(B, axis=(-2, -1))


def rk4(X):
    # Independent state-only integrator. X has any batch shape ending in 3.
    def rhs(Z):
        x, y, z = np.moveaxis(Z, -1, 0)
        return np.stack((10*y-10*x, 28*x-x*z-y, x*y-(8/3)*z), axis=-1)
    states = [X]
    h = .002
    for _ in range(8):
        for _ in range(25):
            a = rhs(X)
            b = rhs(X+h*a/2)
            c = rhs(X+h*b/2)
            d = rhs(X+h*c)
            X = X+(h/6)*(a+2*b+2*c+d)
        states.append(X)
    return np.stack(states, axis=-2)


def fit(truth, indices, sigma, steps=5, dense=False, supplied=None):
    # Balanced signed coordinate perturbations, exact empirical covariance sigma^2 I.
    noise = np.vstack((np.eye(15), -np.eye(15))).reshape(30, 5, 3)*np.sqrt(15)*sigma
    if supplied is not None:
        noise = supplied
    elif dense:
        noise = np.random.default_rng(42).standard_normal((len(truth), 64, 5, 3))*sigma
    else:
        noise = noise[None]
    y = truth[:, None, indices]+noise
    x = y[:, :, 0].copy()
    offsets = np.vstack((np.zeros((1, 3)), np.eye(3), -np.eye(3)))*1e-5
    for _ in range(steps):
        all_states = rk4(x[:, :, None, :]+offsets)
        model = all_states[:, :, :, indices, :].reshape(*x.shape[:2], 7, 15)
        J = ((model[:, :, 1:4]-model[:, :, 4:])/2e-5).swapaxes(-2, -1)
        residual = y.reshape(*x.shape[:2], 15)-model[:, :, 0]
        update = (np.linalg.pinv(J)@residual[..., None])[..., 0]
        x += update
    err = rk4(x)-truth[:, None]
    return np.sqrt(np.mean(np.sum(err**2, axis=-1), axis=1))/sigma, np.max(np.abs(update))


def rms(x):
    return np.sqrt(np.mean(x*x, axis=0))


def same_target():
    # Separate follow-up. Every target time and its noise are shared.
    starts = 21.2+np.arange(16)*.9
    orbit = solve_ivp(vector, (0, 36), [1., 1., 1.], t_eval=starts, **TOL)
    segments = []
    for initial in orbit.y.T:
        sol = solve_ivp(vector, (0, .8), initial, t_eval=np.arange(17)/20, **TOL)
        segments.append(sol.y.T)
    segments = np.array(segments)
    noises = np.random.default_rng(99).standard_normal((16, 64, 9, 3))*.05
    errors = []
    for start in (8, 4, 0):
        record = segments[:, start:start+9]
        noise = noises[:, :, start//2:start//2+5]
        dense, step = fit(record, UNIFORM, .05, supplied=noise)
        if not np.all(np.isfinite(dense)) or step > 1e-5:
            raise AssertionError(('same target', step))
        errors.append(dense[:, 8-start])
    v = np.stack(errors, axis=1)
    print('Fixed target, future / both / past RMS per sigma:', rms(v),
          'middle wins', int(np.sum(v[:,1] < np.minimum(v[:,0], v[:,2]))), 'of 16')


def main():
    X, F = generate()
    ratio = np.exp(-41*GRID/3)
    rel = np.max(np.abs(np.linalg.det(F)/ratio-1))
    print('Maximum relative determinant discrepancy:', rel)
    if rel > 1e-7:
        raise AssertionError(rel)
    print('Symmetry residual:', np.max(np.abs(rk4(X[:, 0]*[-1,-1,1])-rk4(X[:, 0])*[-1,-1,1])))
    menu = [(0, *mid, 8) for mid in combinations(range(1, 8), 3)]
    def score(i):
        return rms(predict(F[:16], i))[4]
    best = min(menu, key=score)
    print('Training winner:', best, 'predicted midpoint', score(best), 'uniform', score(UNIFORM))
    for plan in [UNIFORM, best]:
        predicted = predict(F[16:], plan)
        print('Plan', plan, 'held-out prediction', rms(predicted)[::4])
        for sigma in [.001, .05]:
            observed, step = fit(X[16:], plan, sigma)
            print('sigma', sigma, 'observed / sigma', rms(observed)[::4], 'last max update', step,
                  'middle beats both on', int(np.sum(observed[:, 4] < np.minimum(observed[:, 0], observed[:, 8]))), 'of 16')
            if not np.all(np.isfinite(observed)):
                raise AssertionError('nonfinite fit')
            if sigma == .001 and np.max(np.abs(rms(observed)/rms(predicted)-1)) > .01:
                raise AssertionError('small-noise mismatch')
        dense, step = fit(X[16:], plan, .05, dense=True)
        print('Dense Gaussian / sigma', rms(dense)[::4], 'last max update', step,
              'middle beats both on', int(np.sum(dense[:, 4] < np.minimum(dense[:, 0], dense[:, 8]))), 'of 16')
        if not np.all(np.isfinite(dense)) or step > 1e-5:
            raise AssertionError('dense fit failed')
        if plan == UNIFORM:
            H = F[16:, plan].reshape(16, 15, 3)
            B = F[16:] @ np.linalg.pinv(H)[:, None]
            sig = np.linalg.svd(B, compute_uv=False)
            print('RMS of three sorted local axis scales', rms(sig)[::4])
            vols = np.prod(sig, axis=-1)
            err = np.max(abs(vols/vols[:, :1]-ratio))
            print('Volume identity absolute residual', err)
            if err > 1e-8:
                raise AssertionError('volume mismatch')
    print('Uniform all 32 predicted / sigma by index', rms(predict(F, UNIFORM)))
    same_target()


if __name__ == '__main__':
    main()
