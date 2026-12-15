# Fast exact factoring of up to 128 integers below 2^62 (make.fun bounty).
# Small primes via one gcd with a primorial, deterministic Miller-Rabin,
# Pollard p-1 (stage 1 in one pow, baby/giant stage 2 in C-level products),
# then Pollard-Brent rho with batched gcds for what is left.
import os
from math import gcd, isqrt, prod
from _operator import itemgetter


def _primes(n):
    s = bytearray([1]) * n
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytes(len(range(i * i, n, i)))
    return [i for i in range(n) if s[i]]


SP = _primes(1000)
B2 = 1000 * 1000
PRIM = 1
for _p in SP:
    PRIM *= _p
SIN = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    # n odd, no prime factor below 1000, n >= 10^6
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    m1 = n - 1
    if n < 4759123141:
        bases = (2, 7, 61)
    elif n < 1122004669633:
        bases = (2, 13, 23, 1662803)
    else:
        bases = SIN
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == m1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == m1:
                break
        else:
            return False
    return True


def _sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytes(len(range(i * i, n + 1, i)))
    return s


def setup(B1, B2, D):
    s = _sieve(B2 + D)
    E = 1
    for p in range(2, B1 + 1):
        if s[p]:
            pk = p
            while pk * p <= B1:
                pk *= p
            E *= pk
    # baby residues: odd j < D/2 with gcd(j, D) == 1
    js = [j for j in range(1, D // 2, 2) if gcd(j, D) == 1]
    pos = {j: i for i, j in enumerate(js)}
    nb = len(js)
    k0 = (B1 + D // 2) // D  # first giant step whose window can hold a prime > B1
    # primes outside (B1, B2] are masked out of the sieve first
    s[:B1 + 1] = bytes(B1 + 1)
    s[B2 + 1:] = bytes(len(s) - B2 - 1)
    ij = list(enumerate(js))
    blocks = []
    k = max(k0, 1)
    while k * D - D // 2 <= B2:
        c = k * D
        # b^(kD) == b^j catches the prime kD - j, b^(kD) == b^-j the prime kD + j
        idx = [i for i, j in ij if s[c - j] or s[c + j]]
        if len(idx) == 1:
            blocks.append((k, (lambda t, i=idx[0]: (t[i],))))
        elif idx:
            blocks.append((k, itemgetter(*idx)))
        k += 1
    return E, js, blocks


BACK = None


def back_steps(B1):
    # stage 1 again in passes: every prime once, then the primes whose square
    # is <= B1 once more, and so on; groups of 8 between gcd checks. Factors
    # whose p - 1 needs fewer repeated primes complete in an earlier pass.
    ps = [p for p in SP if p <= B1] if B1 < 1000 else _primes(B1 + 1)
    steps = []
    pk = 1
    while True:
        pk_ps = [p for p in ps if p ** (pk + 1) <= B1 * p]
        if not pk_ps:
            return steps
        for i in range(0, len(pk_ps), 8):
            grp = tuple(pk_ps[i:i + 8])
            steps.append((prod(grp), grp))
        pk += 1


def pm1_back(n):
    # stage 1 caught every prime factor of n at once: find the step that
    # separates them. The orders of another base can end on different primes.
    for b in (3, 5, 7):
        for e, grp in BACK:
            c = pow(b, e, n)
            g = gcd(c - 1, n)
            if g == 1:
                b = c
                continue
            if g != n:
                return g
            for p in grp:
                b = pow(b, p, n)
                g = gcd(b - 1, n)
                if g != 1:
                    break
            if g != n:
                return g
            break
    return 0


def pm1(n, E, js, blocks, D):
    b = pow(3, E, n)
    g = gcd(b - 1, n)
    if g != 1:
        if g != n:
            return g
        global BACK
        if BACK is None:
            BACK = back_steps(PB1)
        return pm1_back(n)
    # baby table b^j (odd j < D/2), then inverses
    b2 = b * b % n
    vals = []
    v = b
    jmax = js[-1]
    want = set(js)
    for j in range(1, jmax + 1, 2):
        if j in want:
            vals.append(v)
        v = v * b2 % n
    binv = pow(b, -1, n)
    b2i = binv * binv % n
    v = binv
    i = 0
    for j in range(1, jmax + 1, 2):
        if j in want:
            vals[i] += v
            i += 1
        v = v * b2i % n
    # b^(kD) + b^-(kD) - (b^j + b^-j) vanishes mod p when the order of b
    # divides kD - j or kD + j: one term covers both primes
    bD = pow(b, D, n)
    bDi = pow(binv, D, n)
    kprev = blocks[0][0]
    t = pow(bD, kprev, n)
    ti = pow(bDi, kprev, n)
    acc = 1
    for k, get in blocks:
        while kprev < k:
            t = t * bD % n
            ti = ti * bDi % n
            kprev += 1
        T = t + ti
        a2 = prod(map(T.__sub__, get(vals))) % n
        h = acc * a2 % n
        if h == 0 or gcd(h, n) != 1:
            g = gcd(acc * a2, n)
            if g != n:
                return g
            g = gcd(a2, n)
            if g != n:
                return g
            for w in get(vals):
                g = gcd(T - w, n)
                if g != 1:
                    return g if g != n else 0
            return 0
        acc = h
    return 0


PB1, PB2, PD = 1500, 50000, 330
PM1 = None


RSOLO = 1024  # each number runs alone through the phases r = 8 .. RSOLO


def brent(n, c, rstop):
    # Pollard-Brent on odd composite n (not a square), phases r = 8, 16, .. rstop.
    # Steps run 8 at a time; 4 differences are multiplied before one reduction.
    # Returns (g, y): 1 < g < n a factor; g == 0 this c failed; g == 1 the
    # budget ran out and y is the state at the end of phase rstop.
    y = 2
    q = 1
    r = 8
    while r <= rstop:
        x = y
        for _ in range(r >> 3):
            y = (y * y + c) % n; y = (y * y + c) % n; y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n; y = (y * y + c) % n; y = (y * y + c) % n
        k = 0
        while k < r:
            ys = y
            for _ in range(min(16, (r - k) >> 3)):
                y1 = (y * y + c) % n; y2 = (y1 * y1 + c) % n; y3 = (y2 * y2 + c) % n; y4 = (y3 * y3 + c) % n
                y5 = (y4 * y4 + c) % n; y6 = (y5 * y5 + c) % n; y7 = (y6 * y6 + c) % n; y = (y7 * y7 + c) % n
                q = q * (x - y1) * (x - y2) * (x - y3) * (x - y4) % n * (x - y5) * (x - y6) * (x - y7) * (x - y) % n
            g = gcd(q, n)
            if g != 1:
                if g == n:
                    g = 1
                    while g == 1:
                        ys = (ys * ys + c) % n
                        g = gcd(x - ys, n)
                    if g == n:
                        return 0, 0
                return g, 0
            k += 128
        r <<= 1
    return 1, y


def rho(n, c=1):
    # unbounded Pollard-Brent, trying c, c+1, ..
    while True:
        g, _ = brent(n, c, 1 << 70)
        if g:
            return g
        c += 1


def multi(ns, ys):
    # Pollard-Brent (c = 1) on up to 4 hard numbers at once, run on their product:
    # every value reduced mod M is also the right value mod each n, so one
    # interpreted step advances all of them. Each lane enters at the end of
    # phase RSOLO with state ys[i]. Returns a factor (or 0: retry alone) per lane.
    M = 1
    for n in ns:
        M *= n
    y = 0
    for n, v in zip(ns, ys):
        m = M // n
        y += v * m * pow(m, -1, n)
    y %= M
    res = [0] * len(ns)
    lanes = list(range(len(ns)))
    q = 1
    r = RSOLO << 1
    while lanes:
        x = y
        for _ in range(r >> 3):
            y = (y * y + 1) % M; y = (y * y + 1) % M; y = (y * y + 1) % M; y = (y * y + 1) % M
            y = (y * y + 1) % M; y = (y * y + 1) % M; y = (y * y + 1) % M; y = (y * y + 1) % M
        k = 0
        while k < r:
            ys0 = y
            for _ in range(min(16, (r - k) >> 3)):
                y1 = (y * y + 1) % M; y2 = (y1 * y1 + 1) % M; y3 = (y2 * y2 + 1) % M; y4 = (y3 * y3 + 1) % M
                y5 = (y4 * y4 + 1) % M; y6 = (y5 * y5 + 1) % M; y7 = (y6 * y6 + 1) % M; y = (y7 * y7 + 1) % M
                q = q * (x - y1) * (x - y2) * (x - y3) * (x - y4) % M * (x - y5) * (x - y6) * (x - y7) * (x - y) % M
            g = gcd(q, M)
            if g != 1:
                for i in lanes[:]:
                    n = ns[i]
                    gi = gcd(g, n)
                    if gi == 1:
                        continue
                    if gi == n:
                        xi = x % n
                        s = ys0 % n
                        gi = 1
                        while gi == 1:
                            s = (s * s + 1) % n
                            gi = gcd(xi - s, n)
                        if gi == n:
                            gi = 0
                    res[i] = gi
                    lanes.remove(i)
                    M //= n
                if not lanes:
                    break
                x %= M
                y %= M
                q %= M
            k += 128
        r <<= 1
    return res


def split(n, out, pend):
    # n has no prime factor below 1000, n > 1. Primes go to out; a composite
    # that survives the solo phases goes to pend with its state.
    if n < B2 or is_prime(n):
        out.append(n)
        return
    r = isqrt(n)
    if r * r == n:
        split(r, out, pend)
        split(r, out, pend)
        return
    # Fermat: two close factors show up within a couple of steps
    a = r + 1
    for _ in range(3):
        b2 = a * a - n
        b = isqrt(b2)
        if b * b == b2:
            split(a - b, out, pend)
            split(a + b, out, pend)
            return
        a += 1
    if pend is None:
        d = rho(n)
    else:
        d, y = brent(n, 1, RSOLO)
        if d == 1:
            global PM1
            if PM1 is None:
                PM1 = setup(PB1, PB2, PD)
            d = pm1(n, PM1[0], PM1[1], PM1[2], PD)
            if not d:
                pend.append((n, y, out))
                return
        if d == 0:
            d = rho(n, 2)
    split(d, out, pend)
    split(n // d, out, pend)


def factor(x, pend):
    # returns [small primes in order, list of large prime factors (unsorted)]
    out = []
    g = gcd(x, PRIM)
    if g > 1:
        for p in SP:
            if g % p == 0:
                x //= p
                out.append(p)
                while x % p == 0:
                    x //= p
                    out.append(p)
                g //= p
                if g == 1:
                    break
    big = []
    if x > 1:
        split(x, big, pend)
    return out, big


def finish(pend):
    # hard cofactors: shared factors first, then batches of 4
    byn = {}
    for n, y, out in pend:
        byn.setdefault(n, [y, []])[1].append(out)
    ns = list(byn)
    found = {}
    for i in range(len(ns)):
        for j in range(i):
            g = gcd(ns[i], ns[j])
            # a shared factor splits whichever of the two it does not equal
            if 1 < g < ns[i]:
                found[ns[i]] = g
            if 1 < g < ns[j]:
                found[ns[j]] = g
    rest = [n for n in ns if n not in found]
    for s in range(0, len(rest), 4):
        grp = rest[s:s + 4]
        for n, d in zip(grp, multi(grp, [byn[n][0] for n in grp])):
            found[n] = d or rho(n, 2)
    for n in ns:
        d = found[n]
        for out in byn[n][1]:
            split(d, out, None)
            split(n // d, out, None)


def main():
    ind = os.environ.get('MAKEFUN_INPUT_DIR') or '/input'
    outd = os.environ.get('MAKEFUN_OUTPUT_DIR') or '/output'
    name = [f for f in os.listdir(ind) if f.endswith('.in')][0]
    with open(os.path.join(ind, name), 'rb') as f:
        toks = f.read().split()
    n = int(toks[0])
    xs = [int(t) for t in toks[1:n + 1]]
    pend = []
    memo = {}
    for x in xs:
        if x not in memo:
            memo[x] = factor(x, pend)
    if pend:
        finish(pend)
    res = {}
    for x, (small, big) in memo.items():
        big.sort()
        res[x] = ' '.join(map(str, small + big))
    with open(os.path.join(outd, name[:-3] + '.out'), 'w') as f:
        f.write('\n'.join([res[x] for x in xs]) + '\n')


main()
