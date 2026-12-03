"""Try to beat the theorems in random games (many-target payoffs, Eq. 11).

    python -m validate.check_theorems [number of games]

A. Stage 2     Does any split on a fine grid pay the TO more than the formula?
B. Theorem 5   Can an agency gain by changing its transfer? Is a transfer
               outside the stated range just as good for the donor?
C. Theorems 3  When their conditions hold at their transfer, is that transfer
   and 4       an equilibrium?
D. City        Does the equilibrium transfer hurt an agency? Does any transfer
               beat ``city_optimal_transfer`` for both agencies together?
"""
import math
import sys

import numpy as np

from scdg import model

SEED = 7
DEFAULT_GAMES = 1500


def random_game(rng):
    """Return a random (phi1, phi2, c1, c2, tau).

    The TO ranges from much weaker to much stronger than both agencies
    together, so that all cases of Theorem 5 occur.
    """
    phi1, phi2 = np.exp(rng.uniform(-2, 2, 2)) * 100
    c1, c2 = np.exp(rng.uniform(-2, 2, 2)) * 100
    tau = (c1 + c2) * math.exp(rng.uniform(math.log(0.05), math.log(5)))
    return phi1, phi2, c1, c2, tau


def agency_payoffs(phi, d, tau):
    """Return ``model.payoff_agency`` for an array of TO budgets ``tau``.

    Written separately, so that check A does not rely on the code it tests.
    """
    tau = np.asarray(tau, float)
    with np.errstate(divide="ignore", invalid="ignore"):    # tau = 0 is replaced below
        payoff = np.where(d < tau, phi * d / (2 * tau), phi * (1 - tau / (2 * d)))
    return np.where(tau <= 0, phi, payoff)


def is_equilibrium(game, r, tie_layer, n=1500, tol=1e-6):
    """Return True if no agency can gain by changing its own transfer.

    ``r`` is the net transfer; the agency that does not give transfers 0. Each
    agency tries ``n`` transfers between 0 and its whole budget, and a few very
    close to its current one. Gains below ``tol`` (relative) count as rounding.
    """
    phi1, phi2, c1, c2, _ = game
    u1, u2 = model.stage1_payoffs(*game, r, tie_layer)
    from_esa, from_ict = max(r, 0.0), max(-r, 0.0)

    def deviations(current, budget):
        nearby = current + budget * np.array([-1e-3, -1e-4, 1e-4, 1e-3])
        candidates = np.concatenate([np.linspace(0, budget, n), nearby])
        return candidates[(candidates >= 0) & (candidates <= budget)]

    for x in deviations(from_esa, c1):
        if model.stage1_payoffs(*game, x - from_ict, tie_layer)[0] > u1 + tol * phi1:
            return False
    for x in deviations(from_ict, c2):
        if model.stage1_payoffs(*game, from_esa - x, tie_layer)[1] > u2 + tol * phi2:
            return False
    return True


def check_best_response(rng, games):
    """A. No split on a fine grid may pay the TO more than the formula."""
    worst = 0.0
    for _ in range(games):
        phi1, phi2, d1, d2, tau = random_game(rng)
        tau1, tau2 = model.to_best_response(phi1, phi2, d1, d2, tau)
        formula = model.payoff_to(phi1, d1, tau1) + model.payoff_to(phi2, d2, tau2)
        split = np.linspace(0, tau, 4001)
        grid = phi1 + phi2 - agency_payoffs(phi1, d1, split) - agency_payoffs(phi2, d2, tau - split)
        worst = max(worst, (grid.max() - formula) / (phi1 + phi2))
    print(f"A. Stage 2: {games} games, largest gain of any grid split over the formula: {worst:.1e}")
    return int(worst > 1e-9)


def check_theorem_5(rng, games):
    """B. The stated transfers are equilibria, and the donor has no others."""
    cases, not_equilibrium, missed = {}, 0, 0
    for _ in range(games):
        game = random_game(rng)
        eq = model.spne(*game)
        cases[eq.case] = cases.get(eq.case, 0) + 1
        if eq.donor == 0:            # an exact tie; there is no transfer to test
            continue
        sign = 1 if eq.donor == 1 else -1
        middle = (eq.low + eq.high) / 2
        not_equilibrium += not all(is_equilibrium(game, sign * x, eq.tie_layer)
                                   for x in {eq.low, middle, eq.high})

        donor = eq.donor - 1         # position of the donor in (ESA, ICT)
        phi, budget = game[donor], game[2 + donor]
        best = model.stage1_payoffs(*game, sign * middle, eq.tie_layer)[donor]
        for x in np.linspace(0, budget, 1500):
            outside = x < eq.low - 1e-3 * budget or x > eq.high + 1e-3 * budget
            if outside and model.stage1_payoffs(*game, sign * x, eq.tie_layer)[donor] > best - 1e-12 * phi:
                missed += 1
                break
    print(f"B. Theorem 5: {games} games {cases}; not an equilibrium: {not_equilibrium}; "
          f"missed another optimum: {missed}")
    return not_equilibrium + missed


def theorem_3_applies(game, r):
    """Return True if the conditions of Theorem 3 hold after the transfer ``r``."""
    phi1, phi2, c1, c2, tau = game
    d1, d2 = c1 - r, c2 + r
    sigma = math.sqrt(phi2 * d2 / (phi1 * d1))
    to_is_stronger = d1 < tau / (1 + sigma) and d2 < sigma * tau / (1 + sigma)
    # With this condition the ICT agency would be the donor (interchanged case).
    ict_gives = (c2 - c1) / (2 * math.sqrt(c1 * c2)) > math.sqrt(phi2 / phi1)
    return to_is_stronger and not ict_gives


def theorem_4_applies(game, r):
    """Return True if the conditions of Theorem 4 hold after the transfer ``r``."""
    phi1, phi2, c1, c2, tau = game
    d1, d2 = c1 - r, c2 + r
    delta = math.sqrt(phi2 * d1 * d2 / phi1)
    return 0 < (tau - delta) / d1 < 1 and d2 / delta < 1


def check_theorems_3_and_4(rng, games):
    """C. Where the theorems apply, their transfer is an equilibrium."""
    failures = 0
    for name, transfer, applies in (
            ("Theorem 3", lambda game: model.thm3_transfer(*game[:4]), theorem_3_applies),
            ("Theorem 4", lambda game: model.thm4_transfer(*game), theorem_4_applies)):
        tried = wrong = 0
        while tried < games // 3:
            game = random_game(rng)
            r = transfer(game)
            if not applies(game, r):
                continue
            tried += 1
            wrong += not is_equilibrium(game, r, tie_layer=2, n=600)
        failures += wrong
        print(f"C. {name}: {tried} games where it applies; not an equilibrium: {wrong}")
    return failures


def check_city(rng, games):
    """D. The equilibrium hurts no agency; d ~ phi is best for the city."""
    hurt = beaten = below_best = 0
    for _ in range(games):
        game = random_game(rng)
        phi1, phi2, c1, c2, _ = game
        eps = phi1 + phi2            # scale for the tolerances below
        eq = model.spne(*game)
        sign = 1 if eq.donor == 1 else -1
        before = model.stage1_payoffs(*game, 0.0, eq.tie_layer)
        after = model.stage1_payoffs(*game, sign * (eq.low + eq.high) / 2, eq.tie_layer)
        hurt += any(a < b - 1e-9 * eps for a, b in zip(after, before))

        best = sum(model.stage1_payoffs(*game, model.city_optimal_transfer(*game[:4]), eq.tie_layer))
        transfers = np.linspace(-c2, c1, 2001)[1:-1]      # both agencies keep something
        grid = max(sum(model.stage1_payoffs(*game, x, eq.tie_layer)) for x in transfers)
        beaten += grid > best + 1e-9 * eps
        below_best += sum(after) < best - 1e-6 * eps
    print(f"D. City: {games} games; equilibrium hurt an agency: {hurt}; some transfer beat "
          f"city_optimal_transfer: {beaten} (equilibrium below the city's best: {below_best})")
    return hurt + beaten


def main(games=DEFAULT_GAMES):
    rng = np.random.default_rng(SEED)
    failures = sum(check(rng, games) for check in
                   (check_best_response, check_theorem_5, check_theorems_3_and_4, check_city))
    print("\nPASS" if failures == 0 else "\nFAIL")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main(int(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_GAMES))
