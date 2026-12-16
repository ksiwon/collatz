"""Finite counting certificate for the reciprocal mean on a primitive odd cycle.

Run with Python >= 3.9, standard library only. See CYCLE_REVIEW_2026-12-16.md.
"""
from collections import defaultdict
from fractions import Fraction as F

M = 2**71
N = 44
UNIT = 500
C = 303
MIN_PERIOD = 72_057_431_991


def log_floor(r):
    h = r.numerator.bit_length() - r.denominator.bit_length()
    return h - (r < 2**h)


def ceiling(r):
    return -(-r.numerator // r.denominator)


def cap_histogram(histogram, capacity):
    """Keep the largest scores with multiplicity, up to the prefix capacity."""
    if sum(histogram.values()) <= capacity:
        return histogram
    kept = {}
    for score in sorted(histogram, reverse=True):
        count = min(capacity, histogram[score])
        kept[score] = count
        capacity -= count
        if not capacity:
            break
    return kept


def backward_cost(hs, u, v, first, M, C, unit, prefix_caps=False):
    """Evaluate each word's minimum rounded prefix sum before merging costs."""
    n = len(hs)
    weights = []
    caps = [0]
    for j, h in enumerate(hs):
        weight = unit * 2**h / (3**j * (u - F(n, M)))
        row = [min(unit, ceiling(weight / 2**d)) - C for d in range(h-j+1)]
        weights.append(row)
        caps.append(caps[-1] + row[0])
        if caps[-1] <= 0:
            return 0, F(0)
    # Values below zero must be remembered. Positive suffix minima affect
    # no earlier minimum, since a prefix can stop just before this suffix.
    tail = None
    for j in reversed(range(n)):
        states = []
        following = defaultdict(int)
        for d, w in enumerate(weights[j]):
            if tail is None:
                k = ceiling((v-u) * M / 2**(hs[j]-d+1))
                following[0] = k - k//3
            else:
                # Allowed next deficits are e < d + H[j+1] - H[j].
                # Increase d one at a time and add only newly allowed states.
                stop = d + hs[j+1] - hs[j]
                for e in range(0 if d == 0 else stop-1, stop):
                    for value, copies in tail[e].items():
                        following[value] += copies
            current = defaultdict(int)
            for value, copies in following.items():
                prefix = w + value
                if prefix + caps[j] <= 0:
                    continue
                current[min(prefix, 0) if j else prefix] += copies
            if prefix_caps and tail is not None and current:
                # For every fixed prefix, starts lie in one class mod 2^(A_j+1).
                # The children for different next valuations are disjoint.
                k = ceiling((v-u) * M / 2**(hs[j]-d+1))
                current = cap_histogram(current, k - k//3)
            states.append(current)
        tail = states
    return sum(tail[0].values()), sum(
        copies * min(first, F(prefix, unit)) for prefix, copies in tail[0].items())


def certificate(*, prefix_cost=True, backward=True, M=M, N=N, C=C, MIN_PERIOD=MIN_PERIOD,
                precision=8, prefix_caps=True):
    """Threshold C/500, rounded in units of 1/(500*precision).

    Prefix caps apply only to backward minimum costs. Set prefix_caps=False
    to use only the leaf capacities. Use backward=False for the earlier
    merged bound or prefix_cost=False for the first-term bound.
    """
    if not isinstance(precision, int) or precision < 1:
        raise ValueError("precision must be a positive integer")
    if M <= N or N < 1 or MIN_PERIOD < 1:
        raise ValueError("require M > N >= 1 and a positive period bound")
    # z = (x0 + N)/M. On each bin H_j = floor(log2(3^j z)) is fixed.
    if not (0 < C < UNIT and M*UNIT + C*N < 2*M*C):
        raise ArithmeticError("initial bin range")
    if (3*M+1)**N * UNIT * M > (3*M)**N * (M * UNIT + C*N):
        raise ArithmeticError("shift too small")
    cuts = sorted({F(1), F(2), F(UNIT, C) + F(N, M)} | {
        F(1 << (3**j).bit_length(), 3**j) for j in range(1, N)})
    total = 0
    surplus = F(0)
    for u, v in zip(cuts, cuts[1:]):
        first = min(F(1), 1 / (u - F(N, M))) - F(C, UNIT)
        if first <= 0:
            continue
        hs = [log_floor(3**j * u) for j in range(N)]
        for j, h in enumerate(hs):
            if not 2**h <= 3**j * u < 3**j * v <= 2**(h+1):
                raise ArithmeticError("bad bin")
        if prefix_cost and backward:
            starts, cost = backward_cost(hs, u, v, first, M, C * precision, UNIT * precision,
                                         prefix_caps)
            total += starts
            surplus += cost
            continue
        subtotal = 0
        unit = UNIT * precision
        scale = first.denominator
        initial = first.numerator * unit
        # (H_j - A_j, rounded prefix excess BEFORE j) -> [words, cost bound].
        states = {(0, 0): [1, initial]}
        for j, h in enumerate(hs):
            weight = unit * 2**h / (3**j * (u - F(N, M)))
            upper = [min(unit, ceiling(weight / 2**d)) for d in range(h-j+1)]
            nxt = defaultdict(lambda: [0, 0])
            copies = [ceiling((v-u) * M / 2**(h-d+1)) for d in range(h-j+1)]
            for (d, balance), (ways, cost) in states.items():
                excess = balance + upper[d] - C * precision
                if excess <= 0:
                    continue
                if prefix_cost:
                    # Sum of minima <= minimum of sums. All words in this
                    # state share the new prefix bound and allowed successors.
                    cost = min(cost, ways * excess * scale)
                if j == N-1:
                    # The possible odd starts form a single progression.
                    # At least one of every three is divisible by 3.
                    fits = copies[d] - copies[d]//3
                    total += ways * fits
                    subtotal += cost * fits
                    continue
                for e in range(d + hs[j+1] - h):
                    entry = nxt[e, excess]
                    entry[0] += ways
                    entry[1] += cost
            states = nxt
        surplus += F(subtotal, unit * scale)
    return total, F(C, UNIT) + surplus / MIN_PERIOD


if __name__ == "__main__":
    exceptions, mean = certificate()
    print("exceptional starts <=", exceptions)
    print("mean <=", ceiling(mean * 10**9), "/ 10^9")
