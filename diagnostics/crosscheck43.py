"""Independent scalar lag-feature comparator and matched-time observer control."""
import numpy as np
from lorenz43 import trajectory, DT, observe, score, COUNT


def features(y):
    # Reversal of the vector reverses the sign of every increment statistic.
    return np.stack([np.mean((y[:, lag:]-y[:, :-lag])**3, axis=1)
                     for lag in (5, 10, 20, 40, 80, 120)], axis=1)


def independent():
    truth = trajectory()
    out = []
    for sd in (.05, .5, 2.):
        rng = np.random.default_rng(430)
        for k in range(3):
            y = truth[:, :, k]+sd*rng.standard_normal(truth.shape[:2])
            # Use even features of x,y to respect their simultaneous sign symmetry.
            obs = y*y if k != 2 else y
            f = features(obs)
            back = features(obs[:, ::-1])
            if not np.allclose(f, -back, rtol=1e-10, atol=1e-8):
                raise AssertionError('lag-feature reversal')
            scale = np.sqrt(np.mean(f[:16]**2, axis=0))
            normal = np.mean(f[:16]/scale, axis=0)
            statistic = (f[16:]/scale)@normal
            # Matched middle two units, instead of final two in each orientation.
            both = np.concatenate((y, y[:, ::-1]))
            _, rate = observe(both, k)
            cut = round(3/DT)
            fw, rv = np.split(score(both[:, :-cut], rate[:, :-cut]), 2)
            a, b = np.count_nonzero(statistic > 0), np.count_nonzero(fw[16:] < rv[16:])
            print('sd', sd, 'xyz'[k], 'held-out lag vs matched model:', a, b, 'of 16')
            out.append((a, b))
    return out


if __name__ == '__main__':
    independent()
