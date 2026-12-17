"""Draws Figs. 2-9 for the Springer version (Computer Modern, one file per figure).

    python figures_springer.py     -> figures_springer/

Run it in the code folder, or with the code folder on PYTHONPATH: it uses figures_style.py and
make_figures.py from there. Same data as make_figures.py; only fonts, sizes and layout differ.
"""
import pathlib
import subprocess

import matplotlib.pyplot as plt

import figures_style as S

OUT = pathlib.Path(__file__).resolve().parent / "figures_springer"
plt.rcParams.update({"text.latex.preamble": r"\usepackage{amsmath,amssymb}", "font.serif": ["Computer Modern Roman"],
                     "font.size": 8, "axes.labelsize": 8, "xtick.labelsize": 8, "ytick.labelsize": 8})
W = 370 / 72   # text width of the template

panels = {}
S.draw_panels(lambda name, size, *a, **k: panels.__setitem__(name, a))   # keep the data, draw below


def draw(ax, name, tag, leg, **where):
    """where: legend position, default is the one of the IEEE figures"""
    curves, xl, yl, xlim, ylim, *rest = panels[name]
    for x, y, lab, color, style, mark in curves:
        ax.plot(x, y, style, marker=mark, color=color, lw=.8, ms=3, mfc="white", mew=.6, label=lab)
    ax.set(xlabel=xl + (f"\n({tag})" if tag else ""), ylabel=yl, xlim=xlim, ylim=ylim)
    where = where or dict(ncol=rest[0] if rest else 1, loc=rest[1] if len(rest) > 1 else "best")
    ax.legend(frameon=False, fontsize=leg, handlelength=1.5, handletextpad=.3, columnspacing=.6,
              labelspacing=.2, borderaxespad=.2, borderpad=.2, **where)


def save(fig, name, **k):
    fig.tight_layout(pad=.2, **k)
    fig.savefig(OUT / f"{name}.pdf")
    plt.close(fig)
    subprocess.run(["pdftoppm", "-r", "150", "-png", "-singlefile", str(OUT / f"{name}.pdf"), str(OUT / name)],
                   check=True, capture_output=True)


OUT.mkdir(exist_ok=True)

fig, ax = plt.subplots(2, 1, figsize=(W, 270 / 72))
draw(ax[0], "fig_2a", "a", 8)
draw(ax[1], "fig_2b", "b", 8)
save(fig, "fig_2", h_pad=.6)

for n in "78":
    fig, ax = plt.subplots(1, 2, figsize=(W, 178 / 72))
    for c, a in zip("ab", ax):
        draw(a, f"fig_{n}{c}", c, 7)
        a.xaxis.label.set_size(7)
    save(fig, f"fig_{n}", w_pad=1.6)

# legends beside the panels, so the empty space above the curves is cut
TOP = {"3a": 90, "3b": 1500, "4b": 105, "4c": 1050, "5b": 105, "5c": 3500, "6b": 105, "6c": 2800}
for n in "3456":
    k = "ab" if n == "3" else "abc"
    fig, ax = plt.subplots(len(k), 1, figsize=(W, len(k) * 122 / 72))
    for c, a in zip(k, ax):
        draw(a, f"fig_{n}{c}", c, 8, loc="center left", bbox_to_anchor=(1.01, .5))
        if n + c in TOP:
            a.set_ylim(top=TOP[n + c])
        t = a.get_ylabel()
        for w in ("Maximum Budget", "Optimal Budget", "TO Budget", "Expected"):
            if w in t:
                t = t.replace(w + " ", w + "\n")
                break
        a.set_ylabel(t)
    save(fig, f"fig_{n}", h_pad=.8)

fig, ax = plt.subplots(figsize=(W, 160 / 72))
draw(ax, "fig_9", "", 8)
save(fig, "fig_9")
print("wrote", OUT)
