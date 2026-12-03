import Scdg.Theorem5

/-!
# Theorem 5 of the Smart City Defense Game

Assumed, not proved: the payoffs of Eq. 11 (known Colonel Blotto results), which are the
definition `UT` in `Scdg/Split.lean`.  Everything after it is proved.

| file       | content                                                     |
|------------|-------------------------------------------------------------|
| `Split`    | stage 2: the TO's best split of its budget (Eq. 19)          |
| `Response` | what the split means for the two agencies                   |
| `Compare`  | inequalities for one real variable                          |
| `Link`     | connects `Response` and `Compare`                           |
| `Core`     | stage 1: what an equilibrium is, Steps 1-3 of the proof      |
| `Cases`    | stage 1: cases (i) to (iv), Step 4 of the proof              |
| `Theorem5` | the final statements, listed below                          |

The lines below print the axioms that each proof uses.  They must be the three standard ones
of Lean (`propext`, `Classical.choice`, `Quot.sound`) and never `sorryAx`.
-/

-- Stage 2 (Eq. 19): the only best split, and all best splits at a tie
#print axioms Scdg.stage2
#print axioms Scdg.stage2_tie_strong
#print axioms Scdg.stage2_tie_weak

-- Stage 1: exactly these transfers are equilibria
#print axioms Scdg.theorem5
#print axioms Scdg.theorem5_swap
#print axioms Scdg.theorem5_tie

-- An SPNE exists for all budgets and game values, and no agency is worse off
#print axioms Scdg.spne_exists
#print axioms Scdg.nobody_worse
