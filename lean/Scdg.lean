import Scdg.Theorem5
import Scdg.Special

/-!
# Theorems 2 to 5 of the Smart City Defense Game

Assumed, not proved: the payoffs of Eq. 11 (known Colonel Blotto results), which are the
definition `UT` in `Scdg/Split.lean`.  Everything after it is proved.

| file       | content                                                         |
|------------|-----------------------------------------------------------------|
| `Split`    | stage 2: the TO's best split (Eq. 19), Step 1 of the proof      |
| `Response` | what the split means for the two agencies                       |
| `Compare`  | inequalities for one real variable                              |
| `Link`     | connects `Response` and `Compare`                               |
| `Core`     | stage 1: what an equilibrium is, Steps 2-4 of the proof          |
| `Cases`    | stage 1: cases (i) to (iv), Step 5 of the proof                  |
| `Theorem5` | Theorem 5: the final statements, listed below                   |
| `Special`  | Theorems 2, 3 and 4 as special cases of Theorem 5, Step 6        |

The lines below print the axioms that each proof uses.  They must be the three standard ones
of Lean (`propext`, `Classical.choice`, `Quot.sound`) and never `sorryAx`.
-/

-- Theorem 5, stage 2 (Eq. 19): the only best split, and all best splits at a tie
#print axioms Scdg.stage2
#print axioms Scdg.stage2_tie_strong
#print axioms Scdg.stage2_tie_weak

-- Theorem 5, stage 1: exactly these transfers are equilibria
#print axioms Scdg.theorem5
#print axioms Scdg.theorem5_swap
#print axioms Scdg.theorem5_tie

-- An SPNE exists for all budgets and game values, and no agency is worse off
#print axioms Scdg.spne_exists
#print axioms Scdg.nobody_worse

-- Theorem 2: the TO is weaker than both agencies
#print axioms Scdg.theorem2_split
#print axioms Scdg.theorem2
#print axioms Scdg.theorem2_swap

-- Theorem 3: the TO is stronger than both agencies together
#print axioms Scdg.theorem3_split
#print axioms Scdg.theorem3
#print axioms Scdg.theorem3_swap

-- Theorem 4: the TO attacks one game on the middle line of Eq. 19
#print axioms Scdg.theorem4_split
#print axioms Scdg.theorem4
#print axioms Scdg.theorem4_swap
