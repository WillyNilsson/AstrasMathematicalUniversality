"""Small-word approximation of adjacent binomial differences."""


def differences(r, scale, guard):
    if r < 2 or scale < 1 or guard < 2*r:
        raise ValueError('require r >= 2, positive scale and guard >= 2r')
    t = r-1
    row = [0]*r
    v = scale*guard
    for j in range(t//2,-1,-1):
        row[j] = row[t-j] = v
        v = v*j//(t-j+1)
    return [(guard//2+a-b)//guard for a,b in zip(row+[0],[0]+row)]
