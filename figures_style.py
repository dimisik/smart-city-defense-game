"""Draw Figures 2-9 of the paper. Run ``python make_figures.py`` to use it.

All text is set by LaTeX in the paper's fonts (times + newtxmath), so drawing
needs LaTeX with ``dvipng``, and ``pdftoppm`` for the PNG copies. Sizes are in
points. Percentage axes reach above 100 only to leave room for the legend.

A curve is a tuple (x, y, label, color, line style, marker).
"""
import pathlib
import shutil
import subprocess
import sys

import matplotlib
matplotlib.use("Agg")                # draw into files; no window is needed
import matplotlib.pyplot as plt
import numpy as np

from make_figures import STRATEGIES, compare, sweep

OUT = pathlib.Path(__file__).resolve().parent / "figures"
REQUIRED_PROGRAMS = ("latex", "dvipng", "pdftoppm")

BLACK = "black"
PEACH = (.85, .325, .098)
PURPLE = (.494, .184, .556)
YELLOW = (.929, .694, .225)
LIGHT_BLUE = (0, .447, .741)
RED = (186 / 255, 12 / 255, 47 / 255)
GRAY = (112 / 255, 123 / 255, 124 / 255)
BLUE = (21 / 255, 67 / 255, 96 / 255)

# Panel sizes (width, height) in points.
HALF, THIRD, WIDE = (124, 117), (150, 104), (250, 108)

# Axis labels used by several panels.
PHYSICAL_TARGETS = r"Number of Physical Battlefields - $|\Theta_1|$"
SOCIAL_TARGETS = r"Number of Cyber-Social Battlefields - $|\Theta_2|$"
ESA_BUDGET = r"Smart City ESA Initial Budget - $c_1$"
BUDGET_DIFFERENCE = r"ICT agency - TO Budget Difference: $c_2-\tau$"
OPTIMAL_TRANSFER = r"Optimal Budget Transfer (\%)"
OPTIMAL_ALLOCATION = r"Optimal TO Budget Allocation (\%)"
SUM_OF_UTILITIES = "Sum of Expected Utilities"

plt.rcParams.update({
    "text.usetex": True, "font.family": "serif",
    "text.latex.preamble": r"\usepackage[T1]{fontenc}\usepackage{times}\usepackage{amsmath}\usepackage[cmintegrals]{newtxmath}",
    "axes.grid": True, "grid.color": "0.87", "grid.linewidth": .4, "axes.linewidth": .5,
    "xtick.major.width": .5, "ytick.major.width": .5, "xtick.major.size": 2, "ytick.major.size": 2,
    "xtick.direction": "in", "ytick.direction": "in", "xtick.top": True, "ytick.right": True,
    "xtick.major.pad": 2, "ytick.major.pad": 2, "axes.labelpad": 1.5, "axes.axisbelow": True})


def plot_panel(name, size, curves, xlabel, ylabel, xlim, ylim, ncol=1, loc="best", fs=6, leg=5):
    """Draw one panel and save it as figures/<name>.pdf and .png.

    ``ncol``, ``loc`` and ``leg`` are the legend's columns, place and font
    size; ``fs`` is the font size of everything else.
    """
    with plt.rc_context({"font.size": fs, "axes.labelsize": fs, "xtick.labelsize": fs, "ytick.labelsize": fs}):
        fig, ax = plt.subplots(figsize=(size[0] / 72, size[1] / 72))     # 72 points = 1 inch
        for x, y, label, color, style, marker in curves:
            ax.plot(x, y, style, marker=marker, color=color, lw=.7, ms=2.6, mfc="white", mew=.55, label=label)
        ax.set(xlabel=xlabel, ylabel=ylabel, xlim=xlim, ylim=ylim)
        ax.legend(ncol=ncol, loc=loc, frameon=False, fontsize=leg, handlelength=1.5, handletextpad=.4,
                  columnspacing=.8, labelspacing=.2, borderaxespad=.2, borderpad=.2)
        fig.tight_layout(pad=.15)
        fig.savefig(OUT / f"{name}.pdf")
        plt.close(fig)
    subprocess.run(["pdftoppm", "-r", "220", "-png", "-singlefile", str(OUT / f"{name}.pdf"), str(OUT / name)],
                   check=True, capture_output=True)


# ----------------------------------------------------------------------------
# Curves that several figures share
# ----------------------------------------------------------------------------
def values_label(v):
    """Return the legend text for the target values ``v = (v1, v2)``."""
    return rf"$v_1$={v[0]}, $v_2$={v[1]}"


def transfer_curves(data, v, marker12, marker21, style12, style21):
    """Transfers in both directions, in percent of the giver's budget."""
    return [(data["x"], 100 * np.maximum(data["r"], 0) / data["c1"],
             r"$r^{1\rightarrow 2}$, " + values_label(v), PEACH, style12, marker12),
            (data["x"], 100 * np.maximum(-data["r"], 0) / data["c2"],
             r"$r^{2\rightarrow 1}$, " + values_label(v), BLACK, style21, marker21)]


def allocation_curves(data, v, tau, marker1, marker2, name1, name2):
    """The TO's split between the layers, in percent of its budget ``tau``."""
    return [(data["x"], data["t1"] / (tau / 100), f"{name1}, " + values_label(v), PURPLE, "-", marker1),
            (data["x"], data["t2"] / (tau / 100), f"{name2}, " + values_label(v), BLACK, ":", marker2)]


def utility_curves(data, v, marker_to, marker_city, city_name):
    """Payoff of the TO, and of both agencies together."""
    return [(data["x"], data["ut"], "TO, " + values_label(v), RED, "-", marker_to),
            (data["x"], data["u1"] + data["u2"], f"{city_name}, " + values_label(v), BLACK, "--", marker_city)]


# ----------------------------------------------------------------------------
# The figures. Each function computes the panels of one figure and hands them
# to ``plot``, which is ``plot_panel`` unless a caller wants only the data.
#
# The small ``game`` functions use loop variables. This is safe because they
# are called before the loop moves on.
# ----------------------------------------------------------------------------
def figure_2(plot):
    """Weak TO: transfers and payoffs against the ICT agency's budget."""
    transfers, utilities = [], []
    for v, m1, m2 in zip(((1, 1), (2, 1), (1, 2)), "od^", "spx"):
        def game(x):
            return dict(n1=50, n2=100, tau=200, c1=800, c2=200 + x, v1=v[0], v2=v[1])
        data = sweep(np.arange(1, 5301, 150), game)
        transfers += transfer_curves(data, v, m1, m2, "-", ":")
        utilities += utility_curves(data, v, m1, m2, "Smart City")
    plot("fig_2a", WIDE, transfers, BUDGET_DIFFERENCE, "Maximum Budget\nTransfer Allowed (\\%)",
         (0, 5500), (-5, 100), 2, "upper right", 7, 6)
    plot("fig_2b", WIDE, utilities, BUDGET_DIFFERENCE, SUM_OF_UTILITIES, (0, 5500), (0, 270), 2, (.22, .12), 7, 6)


def figure_3(plot):
    """Weak TO: transfers and payoffs against the number of social targets."""
    transfers, utilities = [], []
    for v, m1, m2 in zip(((1, 1), (2, 1), (1, 2)), "od^", "spx"):
        def game(x):
            return dict(n1=250, n2=x, tau=200, c1=1500, c2=300, v1=v[0], v2=v[1])
        transfers += transfer_curves(sweep(np.arange(50, 601, 50), game), v, m1, m2, "-", ":")
        utilities += utility_curves(sweep(np.arange(50, 601, 30), game), v, m1, m2, "SC")
    plot("fig_3a", HALF, transfers, SOCIAL_TARGETS, r"Maximum Budget Transfer Allowed (\%)",
         (0, 650), (-5, 130), 2, "upper center", 6, 4.6)
    plot("fig_3b", HALF, utilities, SOCIAL_TARGETS, SUM_OF_UTILITIES, (0, 650), (0, 2050), 1, "upper left", 5.7)


def figure_4(plot):
    """Strong TO: all strategies against the ESA's budget."""
    transfers, allocations, utilities = [], [], []
    for v, m1, m2, n1, n2 in zip(((1, 1), (1, 2), (3, 2)), "oxv", "sdp", "osd", ">px"):
        def game(x):
            return dict(n1=200, n2=200, tau=3500, c1=x, c2=300, v1=v[0], v2=v[1])
        transfers += transfer_curves(sweep(np.arange(1, 4501, 120), game), v, m1, m2, "--", "-")
        data = sweep(np.arange(1, 4501, 150), game)
        allocations += allocation_curves(data, v, 3500, n1, n2, "Phy G.", "Soc G.")
        utilities += utility_curves(data, v, n1, n2, "SC")
    plot("fig_4a", THIRD, transfers, ESA_BUDGET, OPTIMAL_TRANSFER, (0, 4500), (-5, 65), 2, "upper center")
    plot("fig_4b", THIRD, allocations, ESA_BUDGET, OPTIMAL_ALLOCATION, (0, 4500), (-5, 150), 2, "upper center")
    plot("fig_4c", THIRD, utilities, ESA_BUDGET, SUM_OF_UTILITIES, (0, 4500), (0, 1350), 2, "upper right")


def figures_5_and_6(plot):
    """Strong TO: all strategies against the number of physical targets."""
    for number, c1, c2, y_max in (("5", 500, 150, 5000), ("6", 150, 1200, 4000)):
        transfers, allocations, utilities = [], [], []
        for v, m1, m2, n1, n2 in zip(((1, 1), (1, 2), (3, 2)), "oxv", "sdp", "osd", ">px"):
            def game(x):
                return dict(n1=x, n2=800, tau=1000, c1=c1, c2=c2, v1=v[0], v2=v[1])
            data = sweep(np.arange(50, 1051, 50), game)
            transfers += transfer_curves(data, v, m1, m2, "--", "-")
            allocations += allocation_curves(data, v, 1000, n1, n2, "Physical", "Social")
            utilities += utility_curves(data, v, n1, n2, "Smart City")
        plot(f"fig_{number}a", THIRD, transfers, PHYSICAL_TARGETS, OPTIMAL_TRANSFER,
             (0, 1100), (-5, 100), 2, "upper right")
        plot(f"fig_{number}b", THIRD, allocations, PHYSICAL_TARGETS, OPTIMAL_ALLOCATION,
             (0, 1100), (-5, 160), 2, "upper right")
        plot(f"fig_{number}c", THIRD, utilities, PHYSICAL_TARGETS, SUM_OF_UTILITIES,
             (0, 1100), (0, y_max), 2, "upper left", 6, 4.4)


STRATEGY_NAMES = {"none": "No Transfer", "random": "Random Transfer", "spne": "SCDG"}


def figures_7_and_8(plot):
    """Comparison of the three strategies: TO against both agencies together."""
    def panel(figure, xlabel, xlim, ylim, loc):
        curves, sweeps = [], compare(figure)
        for strategy, color, m1, m2 in zip(STRATEGIES, (GRAY, YELLOW, BLACK), "d^x", "sop"):
            data, name = sweeps[strategy], STRATEGY_NAMES[strategy]
            curves.append((data["x"], data["ut"], "TO - " + name, color, "-", m1))
            curves.append((data["x"], data["u1"] + data["u2"], "SC - " + name, color, "--", m2))
        plot("fig_" + figure, HALF, curves, xlabel, "Average Sum of Expected Utilities", xlim, ylim, 1, loc)

    panel("7a", BUDGET_DIFFERENCE, (0, 5000), (0, 210), "center right")
    panel("7b", SOCIAL_TARGETS, (0, 1050), (0, 1700), "upper left")
    panel("8a", ESA_BUDGET, (0, 5500), (0, 2000), "upper right")
    panel("8b", PHYSICAL_TARGETS, (0, 1100), (0, 1900), "upper left")


def figure_9(plot):
    """Comparison of the three strategies: each agency separately."""
    curves, sweeps = [], compare("9")
    for strategy, color1, color2, m1, m2 in zip(STRATEGIES, (GRAY, RED, PEACH), (BLUE, LIGHT_BLUE, BLACK),
                                                "vxp", ">do"):
        data, name = sweeps[strategy], STRATEGY_NAMES[strategy]
        curves.append((data["x"], data["u1"], "ESA - " + name, color1, "--", m1))
        curves.append((data["x"], data["u2"], "ICT - " + name, color2, ":", m2))
    plot("fig_9", WIDE, curves, PHYSICAL_TARGETS, "Average Expected Utilities",
         (0, 1100), (0, 600), 2, "upper left", 7, 6)


def draw_panels(plot=plot_panel):
    """Compute all panels and hand each of them to ``plot``."""
    for figure in (figure_2, figure_3, figure_4, figures_5_and_6, figures_7_and_8, figure_9):
        figure(plot)


def draw_overview():
    """Save all panels on one sheet, figures/overview.png, for a quick look."""
    names = sorted(path.stem for path in OUT.glob("fig_*.png"))
    with plt.rc_context({"text.usetex": False, "axes.grid": False}):
        fig, axes = plt.subplots(4, 5, figsize=(22, 16))
        for ax in axes.flat:
            ax.axis("off")
        for ax, name in zip(axes.flat, names):
            ax.imshow(plt.imread(OUT / f"{name}.png"))
            ax.set_title(name, fontsize=12)
        fig.tight_layout()
        fig.savefig(OUT / "overview.png", dpi=75)
        plt.close(fig)
    return names


def draw_all():
    """Draw everything, or stop before touching any file if a program is missing."""
    missing = [program for program in REQUIRED_PROGRAMS if shutil.which(program) is None]
    if missing:
        sys.exit("Cannot draw the figures. Please install: " + ", ".join(missing))
    OUT.mkdir(exist_ok=True)
    draw_panels()
    print("wrote", ", ".join(draw_overview()))
