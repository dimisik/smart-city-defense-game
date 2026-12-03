"""Check the equilibria shown in the figures with the exact payoffs (Eq. 9).

    python -m validate.check_figures

Theorem 5 assumes very many targets (Eq. 11), but the figures show payoffs for
the given number of targets (Eq. 9). Here all players use Eq. 9, and the check
asks whether anyone could then gain by changing its own plan:

TO       Does another split of its budget pay more?
Agencies Does another transfer pay more, if the TO answers it with a best split?

Splits and transfers are searched on a grid.
"""
from unittest import mock

import numpy as np

import figures_style
import make_figures
from scdg import model, vector

SPLITS = np.linspace(0, 1, 2001)       # shares of the TO budget tried on layer 1
TRANSFERS = np.linspace(0, 1, 61)      # shares of an agency's budget tried as transfer
TOLERANCE_TO = 1e-9                    # largest accepted gain of the TO
TOLERANCE_AGENCY = 1e-3                # largest accepted gain of an agency


def games_in_figures():
    """Return the arguments of every equilibrium that the figures show."""
    games, solve = set(), make_figures.solve

    def record(n1, n2, tau, c1, c2, v1=1, v2=1, r=None):
        if r is None:
            games.add(tuple(float(x) for x in (n1, n2, tau, c1, c2, v1, v2)))
        return solve(n1, n2, tau, c1, c2, v1, v2, r)

    with mock.patch.object(make_figures, "solve", record):
        figures_style.draw_panels(plot=lambda *args, **kwargs: None)
    return sorted(games)


def best_answer(n1, n2, v1, v2, d1, d2, tau, tie_layer):
    """Return ``(ESA payoff, ICT payoff, gain)`` after the TO's best split.

    The split of Theorem 5 is used if no split on the grid pays the TO more.
    Otherwise it is the best one on the grid, and ``gain`` is how much more it
    pays, as a share of the total value of both layers.
    """
    phi1, phi2 = n1 * v1, n2 * v2
    theorem_5 = model.to_best_response(phi1, phi2, d1, d2, tau, tie_layer)[0]
    tau1 = np.append(SPLITS * tau, theorem_5)
    u1 = vector.payoff_exact(n1, v1, d1, tau1)
    u2 = vector.payoff_exact(n2, v2, d2, tau - tau1)
    lost = u1 + u2
    gain = (lost[-1] - lost.min()) / (phi1 + phi2)
    best = -1 if gain <= TOLERANCE_TO else int(lost.argmin())
    return u1[best], u2[best], gain


def main():
    games = games_in_figures()
    gain_to = gain_esa = gain_ict = 0.0
    for n1, n2, tau, c1, c2, v1, v2 in games:
        phi1, phi2 = n1 * v1, n2 * v2
        eq = model.spne(phi1, phi2, c1, c2, tau)
        r = eq.net_transfer
        from_esa, from_ict = max(r, 0.0), max(-r, 0.0)

        def play(net):
            return best_answer(n1, n2, v1, v2, c1 - net, c2 + net, tau, eq.tie_layer)

        u1, u2, gain = play(r)
        gain_to = max(gain_to, gain)
        for share in TRANSFERS[:-1]:         # nobody gives everything away
            gain_esa = max(gain_esa, (play(share * c1 - from_ict)[0] - u1) / phi1)
            gain_ict = max(gain_ict, (play(from_esa - share * c2)[1] - u2) / phi2)

    print(f"{len(games)} equilibria; largest gain from changing one's own plan:")
    print(f"  TO   {gain_to:.1e} of the value of both layers")
    print(f"  ESA  {gain_esa:.1e} of the value of layer 1")
    print(f"  ICT  {gain_ict:.1e} of the value of layer 2")
    passed = gain_to <= TOLERANCE_TO and max(gain_esa, gain_ict) <= TOLERANCE_AGENCY
    print("PASS" if passed else "FAIL")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
