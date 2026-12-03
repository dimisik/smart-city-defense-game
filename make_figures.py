"""Compute the data of the paper's figures, and draw them.

    python make_figures.py            draw Figures 2-9 into figures/
    python make_figures.py --numbers  only print the numbers behind Figures 7-9

Two choices apply to all figures:
  * If several transfers are optimal, the largest one is shown.
  * The TO always answers the transfer that was really made, also in the
    strategies "no transfer" and "random transfer".

The transfers and the TO's split come from Theorem 5 (many targets). The payoffs
are the exact ones for the given number of targets (Eq. 9).
"""
import argparse

import numpy as np

from scdg import model, vector

N_RANDOM = 10_000        # random transfers per point in Figures 7-9
SEED = 1                 # fixed, so that every run gives the same figures
STRATEGIES = ("none", "random", "spne")

# The quantities a sweep records for every point, besides c1 and c2.
RECORDED = ("r", "u1", "u2", "ut", "t1", "t2")


def solve(n1, n2, tau, c1, c2, v1=1, v2=1, r=None):
    """Play one game and return the results as a dict.

    Args:
        n1, n2: number of targets in layer 1 and 2.
        tau, c1, c2: budgets of the TO, the ESA and the ICT agency.
        v1, v2: value of one target in layer 1 and 2.
        r: net transfer (a number or an array); None means the equilibrium one.

    Returns:
        r (net transfer), u1, u2, ut (payoffs of ESA, ICT, TO), t1, t2 (the
        TO's split) and case (see ``model.Equilibrium``).
    """
    phi1, phi2 = n1 * v1, n2 * v2
    eq = model.spne(phi1, phi2, c1, c2, tau)
    r = np.asarray(eq.net_transfer if r is None else r, float)
    d1, d2 = c1 - r, c2 + r
    t1, t2 = vector.best_response(phi1, phi2, d1, d2, tau, eq.tie_layer)
    u1 = vector.payoff_exact(n1, v1, d1, t1)
    u2 = vector.payoff_exact(n2, v2, d2, t2)
    return dict(r=r, u1=u1, u2=u2, ut=phi1 + phi2 - u1 - u2, t1=t1, t2=t2, case=eq.case)


def sweep(xs, make_game, strategy="spne"):
    """Solve one game per value in ``xs`` and return a dict of arrays.

    Args:
        xs: values of the parameter on the horizontal axis.
        make_game: function that turns such a value into the arguments of
            ``solve``.
        strategy: "none", "random" (mean over N_RANDOM transfers) or "spne".
    """
    out = {key: [] for key in RECORDED + ("c1", "c2")}
    for x in xs:
        game = make_game(x)
        if strategy == "spne":
            r = None
        elif strategy == "none":
            r = 0.0
        else:
            # Both agencies give a uniformly random share of their budget.
            # Every point restarts the generator: with the same random shares
            # everywhere, the curves are smooth.
            rng = np.random.default_rng(SEED)
            r = rng.random(N_RANDOM) * game["c1"] - rng.random(N_RANDOM) * game["c2"]
        result = solve(**game, r=r)
        for key in RECORDED:
            out[key].append(float(np.mean(result[key])))
        out["c1"].append(game["c1"])
        out["c2"].append(game["c2"])
    return {key: np.array(values) for key, values in out.items()} | {"x": np.array(xs)}


# Settings of the comparisons: (values on the horizontal axis, game for a value).
COMPARISONS = {
    "7a": (np.arange(1, 4801, 150), lambda x: dict(n1=100, n2=100, tau=200, c1=800, c2=200 + x)),
    "7b": (np.arange(50, 1001, 60), lambda x: dict(n1=500, n2=x, tau=200, c1=1500, c2=300)),
    "8a": (np.arange(1, 5501, 250), lambda x: dict(n1=800, n2=800, tau=3500, c1=x, c2=1000)),
    "8b": (np.arange(50, 1051, 50), lambda x: dict(n1=x, n2=800, tau=1000, c1=150, c2=1200)),
    "9": (np.arange(50, 1051, 50), lambda x: dict(n1=x, n2=800, tau=1000, c1=500, c2=150)),
}


def compare(figure):
    """Return the sweeps of one comparison as a dict: strategy -> sweep."""
    xs, make_game = COMPARISONS[figure]
    return {strategy: sweep(xs, make_game, strategy) for strategy in STRATEGIES}


def print_numbers():
    """Print how the three strategies of Figures 7-9 compare."""
    for figure, (xs, _) in COMPARISONS.items():
        data = compare(figure)
        total = {s: data[s]["u1"] + data[s]["u2"] for s in STRATEGIES}
        eps = 1e-6 * total["spne"].max()     # differences below this are rounding
        random_leads = total["random"] > total["spne"] + eps

        def largest_lead(a, b):
            return 100 * ((total[a] - total[b]) / total[b]).max()

        def points_where_worse(strategy, agency):
            return int((data[strategy][agency] < data["none"][agency] - eps).sum())

        print(f"Figure {figure}: {len(xs)} points")
        print(f"  SPNE total at least that of no transfer: {(total['spne'] >= total['none'] - eps).sum()} points"
              f" (strictly more: {(total['spne'] > total['none'] + eps).sum()})")
        print(f"  random total above SPNE total:           {random_leads.sum()} points"
              f" (x = {[int(x) for x in xs[random_leads]]})")
        print(f"  largest lead: random over SPNE {largest_lead('random', 'spne'):.1f}%,"
              f" SPNE over random {largest_lead('spne', 'random'):.1f}%,"
              f" SPNE over none {largest_lead('spne', 'none'):.1f}%")
        for strategy in ("spne", "random"):
            print(f"  points where {strategy} is worse than no transfer:"
                  f" ESA {points_where_worse(strategy, 'u1')}, ICT {points_where_worse(strategy, 'u2')}")


def main():
    parser = argparse.ArgumentParser(description="Draw Figures 2-9 of the paper.")
    parser.add_argument("--numbers", action="store_true",
                        help="only print the numbers behind Figures 7-9")
    if parser.parse_args().numbers:
        print_numbers()
    else:
        # Imported here because drawing needs LaTeX and the numbers do not.
        import figures_style
        figures_style.draw_all()


if __name__ == "__main__":
    main()
