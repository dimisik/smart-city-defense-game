# Smart City Defense Game (SCDG)

Python code for the paper **"Smart City Defense Game: Strategic Resource Management during
Socio-Cyber-Physical Attacks"** by Dimitrios Sikeridis and Michael Devetsikiotis
([arXiv:2201.11342](https://arxiv.org/abs/2201.11342)).

With this code you can:

- **solve** the game: find the best budget transfer between two city agencies, and the attacker's best answer
- **draw** Figures 2–9
- **check** the math: algebra, random games, small exact games, the games in the figures
- **prove** it: Theorems 2 to 5 are fully proved in Lean 4 (and the steps of Theorem 5 in Z3)

![The Smart City Defense Game](figures/model.png)

## The game

There are three players:

| Player | Protects or attacks | Budget |
|---|---|---|
| Emergency Service Agency (ESA) | protects the physical layer (layer 1) | `c1` |
| ICT agency | protects the cyber-social layer (layer 2) | `c2` |
| Terrorist Organization (TO) | attacks both layers | `tau` |

The game has three steps:

1. **Transfer.** The agencies may move budget between them. The new budgets are `d1` and `d2`.
2. **Split.** The TO sees `d1` and `d2`, then splits its budget: `tau = tau1 + tau2`.
3. **Fight.** Each layer is a Colonel Blotto game: both sides spread their budget over the targets,
   and whoever puts more on a target wins it.

`phi1` and `phi2` are the total values of the layers (number of targets × value of one target).

A transfer happens only if it leaves no agency worse off. The solution is a subgame perfect
Nash equilibrium (SPNE): no player can gain by changing its own plan at any step.

## Quick start

You need Python 3.10 or newer. Run everything from this folder.

**Windows**

```
python -m venv .venv
.venv\Scripts\activate
pip install -r requirements.txt
```

**Linux / macOS**

```
python3 -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt
```

Test that it works (about 1 minute; the last line should say `PASS`):

```
python -m validate.check_theorems
```

## Solve your own game

```python
from scdg import model

game = dict(phi1=800, phi2=800, c1=1000, c2=200, tau=900)

eq = model.spne(**game)
print(eq)
# Equilibrium(case='Thm4', donor=1, low=169.23..., high=169.23..., high_needs_tie_break=False)

r = eq.net_transfer
print(model.stage1_payoffs(**game, r=0))    # (618.9, 178.9)  no transfer
print(model.stage1_payoffs(**game, r=r, tie_layer=eq.tie_layer))   # (633.3, 266.7)  best transfer

d1, d2 = game["c1"] - r, game["c2"] + r
print(model.to_best_response(800, 800, d1, d2, 900, eq.tie_layer))   # (346.2, 553.8)  the TO's split
```

(Numbers in the comments are rounded.) Here the ESA gives 169.2 to the ICT agency, and **both** agencies gain.

What `spne` returns:

| Field | Meaning |
|---|---|
| `case` | which case of the solution applies (table below) |
| `donor` | who gives: 1 = ESA, 2 = ICT agency, 0 = nobody. The donor's best transfer can still be 0 |
| `low`, `high` | smallest and largest best transfer (never negative) |
| `high_needs_tie_break` | `True` if `high` is best only when the TO breaks a tie in the donor's favor |
| `net_transfer` | `high` with a sign: positive means ESA → ICT, negative means ICT → ESA |
| `tie_layer` | the layer the TO attacks first if both are equally attractive; pass it to the functions below |

| `case` | Meaning |
|---|---|
| `"Thm3"` | strong TO (Theorem 3 and its extension in Theorem 5) |
| `"Thm4"` | TO in between (Theorem 4 and its extension in Theorem 5) |
| `"cap"` | the best transfer makes both layers equally attractive to the TO |
| `"flat"` | every transfer from `low` to `high` is equally good (includes Theorem 2) |
| `"none"` | the layers are already equally attractive: no transfer |

`spne` accepts only positive numbers and raises a `ValueError` otherwise.

Main functions in `scdg/model.py`:

| Function | Gives |
|---|---|
| `spne` | the equilibrium transfer, for any budgets (Theorem 5) |
| `to_best_response` | the TO's best split |
| `stage1_payoffs` | both agencies' payoffs after a transfer |
| `payoff_agency`, `payoff_to` | payoffs of one fight with very many targets |
| `payoff_exact` | an agency's payoff in one fight with a finite number of targets (3 or more) |
| `city_optimal_transfer` | the transfer that is best for both agencies *together* |

Equation, theorem and figure numbers in the code and in this file are those of the paper.
Step numbers are those of the proof of Theorem 5 in the journal version, which has Steps 1–7.
The proof in arXiv v2 has Steps 1–4; they are Steps 2–5 here.
`spne` uses the payoffs for very many targets (Eq. 11). The figures use that transfer and the
matching TO split, and then compute the payoffs shown with `payoff_exact` (Eq. 9).

## Draw the figures

| Command | Result | Time |
|---|---|---|
| `python make_figures.py` | Figures 2–9 in `figures/`, one file per panel | 30 s |
| `python figures_springer.py` | Figures 2–9 in the layout of the journal version, one file per figure, in `figures_springer/` | 10 s |
| `python make_figures.py --numbers` | no figures, only the numbers behind Figures 7–9 | 1 s |

Drawing needs **LaTeX** (with the `times` and `newtxmath` packages), **`dvipng`**, and **`pdftoppm`**
(part of Poppler). TeX Live includes all three. `--numbers` needs none of them.
Percentage axes reach above 100 only to leave room for the legend.

## Check the math

| Command | What it does | Result | Time |
|---|---|---|---|
| `python -m validate.check_formulas` | checks the paper's formulas (SymPy) | all 29 correct: 19 by algebra, 10 by 40-digit numbers | 4 s |
| `python -m validate.check_theorems` | plays random games and searches for a better move than the theorems give | none found | 45 s |
| `python -m validate.check_blotto` | solves small Blotto games exactly, to test `payoff_exact` | largest gap 0.022 of the total value, at the finest grid | 12 s |
| `python -m validate.check_figures` | searches for a better move in the 565 equilibria drawn in the figures, with `payoff_exact` | none found | 25 s |
| `python -m validate.check_z3` | proves the steps of Theorem 5 (Z3) | all 99 proved: about 96 by Z3, the rest by Lean (the split depends on your computer) | 3 min |
| `lake build` (in `lean/`) | proves Theorems 2 to 5 (Lean 4) | proved | long the first time |

The proofs take the payoffs of Eq. 11 as given (known Colonel Blotto results).

### Lean proof (optional)

You need [elan](https://github.com/leanprover/elan) (it installs Lean 4.36.0 for you) and several GB of disk space.

```
cd lean
lake exe cache get
lake build
```

It worked if the last lines list only `propext`, `Classical.choice` and `Quot.sound`.
These are Lean's standard axioms. If you see `sorryAx`, a proof is missing. Warnings about `module` are harmless.

The main theorems of Theorem 5 (in `lean/Scdg/Theorem5.lean`):

| Theorem | What it says |
|---|---|
| `stage2` | the TO's split of Theorem 5 is the only best one, if the layers are not equally attractive |
| `stage2_tie_weak`, `stage2_tie_strong` | all best splits, if the layers are equally attractive |
| `theorem5` | exactly the transfers of cases (i) to (iv) are equilibria, whenever the TO plays a best split |
| `theorem5_swap` | the same with the two agencies exchanged |
| `theorem5_tie` | no transfer, if the layers are equally attractive from the start |
| `spne_exists` | an SPNE exists for all budgets and values |
| `nobody_worse` | no agency is worse off than without a transfer, and the receiver of a transfer gains |

Theorems 2, 3 and 4 (in `lean/Scdg/Special.lean`) are proved as special cases of Theorem 5,
as in Step 6 of its proof:

| Theorem | What it says |
|---|---|
| `theorem2_split`, `theorem3_split`, `theorem4_split` | the TO's split in Theorems 2, 3 and 4 |
| `theorem2`, `theorem2_swap` | every transfer of the family in Theorem 2 is an equilibrium |
| `theorem3`, `theorem3_swap` | the transfer of Theorem 3 is the only equilibrium |
| `theorem4`, `theorem4_swap` | the transfer of Theorem 4 is the only equilibrium |

The payoffs of Eq. 11 hold for every budget ratio, so the lower bounds `2/|Θᵢ|` in Theorems 2-4
always hold and are left out. In Theorem 2 the condition `τ < c₂ + r̄` is not needed: it follows
from the others.

The proof in plain words:

1. An agency's payoff depends only on how strong the attack on it is, compared to its own budget.
   A stronger attack means a smaller payoff.
2. Giving more than the point where both layers are equally attractive never pays. Giving budget
   back never pays either. So the donor simply picks the transfer that makes the attack on itself smallest.
3. The size of that attack depends on one number only (`q` in `lean/Scdg/Compare.lean`). Finding its
   minimum gives cases (i) to (iv).

## Folder structure

```
scdg/
  model.py               the game: payoffs, TO's best split, equilibrium
  vector.py              the same for many values at once (used by the figures)
make_figures.py          data and drawing of Figures 2-9
figures_style.py         fonts, colors and layout of the figures
figures_springer.py      the same figures in the layout of the journal version
figures/                 finished figures (PDF and PNG)
validate/
  check_formulas.py      formulas (SymPy)
  check_theorems.py      random games
  check_blotto.py        small exact Blotto games
  check_figures.py       the games in the figures
  check_z3.py            proofs by Z3
lean/
  Scdg.lean              start here: lists the files and the theorems
  Scdg/                  proofs of Theorems 2 to 5 in Lean 4
requirements.txt         Python packages
CITATION.cff             how to cite (GitHub reads it)
LICENSE                  MIT
```

## Tested with

Windows 11, Python 3.12.10, numpy 2.5.5, scipy 1.18.1, matplotlib 3.11.2, sympy 1.14.0,
z3-solver 5.4.1.0, Lean 4.36.0 with Mathlib 4.36.0.

## Cite

```bibtex
@misc{sikeridis2022scdg,
  title         = {Smart City Defense Game: Strategic Resource Management during Socio-Cyber-Physical Attacks},
  author        = {Sikeridis, Dimitrios and Devetsikiotis, Michael},
  year          = {2022},
  eprint        = {2201.11342},
  archivePrefix = {arXiv},
  primaryClass  = {cs.GT}
}
```

## License

[MIT](LICENSE). You may use, change and share the code. Please keep the copyright and license notice.
