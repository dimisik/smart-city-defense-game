"""Check Eq. 9 (``payoff_exact``) by solving small Colonel Blotto games exactly.

    python -m validate.check_blotto

If budgets come in whole units, the game has finitely many strategies, and a
linear program gives its exact value. As the unit gets smaller, that value must
approach Eq. 9, which is for budgets that can be divided freely.

Ties on a target go to the player with the larger budget, as in Roberson
(2006). If ties are split instead, the values come down to Eq. 9 more slowly
when one player is far weaker than the other.
"""
import numpy as np
from scipy.optimize import linprog

from scdg.model import payoff_exact

# (targets, weaker budget, stronger budget); together they cover all branches of Eq. 9.
GAMES = [(3, 5, 6), (3, 5, 7), (3, 4, 5), (3, 3, 5), (3, 5, 11), (3, 4, 9), (3, 7, 18), (3, 9, 25),
         (4, 3, 4), (4, 3, 5), (4, 4, 9), (4, 2, 5), (4, 5, 17), (4, 4, 13)]

MAX_UNITS = {3: 60, 4: 40}   # finest grid per number of targets (limits the run time)
MAX_STEPS = 8                # number of grids tried per game
TOLERANCE = 0.025            # largest accepted gap at the finest grid


def partitions(total, n, largest=None):
    """Yield all ways to write ``total`` as ``n`` non-increasing whole numbers >= 0."""
    largest = total if largest is None else largest
    if n == 1:
        if total <= largest:
            yield (total,)
        return
    for first in range(min(total, largest), -1, -1):
        if first * n < total:    # even n numbers of this size would not be enough
            break
        for rest in partitions(total - first, n - 1, first):
            yield (first,) + rest


def blotto_value(units_a, units_b, n, tie_share):
    """Return the share of the ``n`` targets that player A wins in equilibrium.

    Targets are identical, so it is enough to consider strategies that assign a
    partition of the budget to the targets in random order.

    Args:
        units_a, units_b: budgets of A and B in whole units.
        tie_share: share of a tied target that A receives.
    """
    strategies_a = [np.array(p) for p in partitions(units_a, n)]
    strategies_b = [np.array(p) for p in partitions(units_b, n)]
    payoff = np.zeros((len(strategies_a), len(strategies_b)))
    for i, a in enumerate(strategies_a):
        for j, b in enumerate(strategies_b):
            # In random order, each entry of a meets each entry of b equally often.
            lead = a[:, None] - b[None, :]
            payoff[i, j] = ((lead > 0) + tie_share * (lead == 0)).sum() / n**2

    # Maximize w subject to: A's mixed strategy earns at least w against every
    # strategy of B. The variables are A's probabilities, followed by w.
    rows, columns = payoff.shape
    result = linprog(c=np.r_[np.zeros(rows), -1],
                     A_ub=np.c_[-payoff.T, np.ones(columns)], b_ub=np.zeros(columns),
                     A_eq=[np.r_[np.ones(rows), 0]], b_eq=[1],
                     bounds=[(0, None)] * rows + [(None, None)])
    if not result.success:
        raise RuntimeError(f"linear program failed: {result.message}")
    return -result.fun


def main():
    print("n  weak/strong    Eq. 9     exact value with finer and finer units")
    worst = 0.0
    for n, weak, strong in GAMES:
        expected = payoff_exact(n, 1 / n, weak, strong)
        values, k = [], 1
        while strong * k <= MAX_UNITS[n] and len(values) < MAX_STEPS:
            values.append(blotto_value(weak * k, strong * k, n, tie_share=0.0))
            k += 1
        gap = abs(values[-1] - expected)
        worst = max(worst, gap)
        print(f"{n}  {weak:2d}/{strong:<2d} = {weak / strong:.3f}  {expected:.4f}   "
              + " ".join(f"{value:.4f}" for value in values) + f"   gap {gap:.4f}")

    passed = worst <= TOLERANCE
    print(f"\nlargest gap at the finest grid: {worst:.4f} (allowed: {TOLERANCE})")
    print("PASS" if passed else "FAIL")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
