# Batched Brent Factorer

[![make.fun · u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb](https://make.fun/badge/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb.svg)](https://make.fun/bounty/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb)
[![rank](https://make.fun/badge/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb/ST221/batched-brent-factorer/rank.svg)](https://make.fun/bounty/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb)
[![reward](https://make.fun/badge/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb/ST221/batched-brent-factorer/reward.svg)](https://make.fun/bounty/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb)

Pure-Python prime factorisation of up to 128 integers below 2^62, standard library only.

## Use

    MAKEFUN_INPUT_DIR=in MAKEFUN_OUTPUT_DIR=out python3 -P -s main.py

Reads the one `<id>.in` file in the input directory (default `/input`) and writes `<id>.out` (default `/output`): one line per number, its prime factors in non-decreasing order.

## How it works

- Primes below 1,000 come out through one gcd with their product, then division only by the primes that divide it.
- Deterministic Miller-Rabin: bases (2, 7, 61) below 4,759,123,141, (2, 13, 23, 1662803) below 1.12e12, and Sinclair's seven bases up to 2^64.
- Perfect squares are split with `isqrt`.
- Fermat's method for three steps catches two factors that sit close together.
- Pollard p-1 runs before rho: stage 1 (B1 = 1,500) is a single `pow` with the product of all prime powers below B1, so it runs in C; stage 2 (to B2 = 50,000) uses baby and giant steps with D = 330, where one term b^(kD) + b^-(kD) - (b^j + b^-j) covers both primes kD - j and kD + j, and each block of terms is multiplied by `math.prod` over a `map`. It splits about half of the hard semiprimes for a fraction of rho's cost. When stage 1 catches every prime factor at once (gcd = n, as for 2^62 - 1, whose factors 715827883 and 2147483647 both have smooth p - 1), stage 1 is redone in passes (each prime once, then the squares, and so on) with a gcd after every 8 primes, for the bases 3, 5 and 7, instead of falling back to rho.
- Pollard-Brent rho, 8 steps per loop pass with one reduction per four differences.
- Hard numbers that survive a short solo run are factored together, up to four at a time, by running one rho on the product of their moduli: a value reduced mod the product is the right value mod each number, so one interpreted step advances all of them. A lane that finds its factor drops out and the modulus shrinks.
- Hard cofactors that share a prime are split by a gcd first. Repeated inputs are factored once. Fully deterministic (fixed seeds).
