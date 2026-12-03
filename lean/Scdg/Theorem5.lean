import Mathlib
import Scdg.Cases

/-!
Theorem 5 of the paper, put together from the other files.

`φ₁, φ₂` are the game values, `c₁, c₂` the budgets of the ESA and the ICT agency, `τ` the TO's
budget, `x = r^{1→2}` and `y = r^{2→1}` the transfers.
-/

namespace Scdg

/-! ### Stage 2: the TO's best split (Eq. 19). -/

section stage2
variable {φ₁ φ₂ d₁ d₂ τ t : ℝ}

/-- Eq. 19 is the only best split, unless both games are equally attractive. -/
theorem stage2 (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ < φ₂ / d₂) : IsBest φ₁ φ₂ d₁ d₂ τ t ↔ t = best₁ φ₁ φ₂ d₁ d₂ τ := by
  constructor
  · intro h
    have a := (h.eq h1 h2 h3 h4 hτ hh).1
    rw [← best₁_div h1 h2 h3 h4 hτ] at a
    exact (div_left_inj₀ h3.ne').mp a
  · rintro rfl
    exact best₁_mem h1 h2 h3 h4 hτ hh.le

/-- The same if both games are equally attractive and `τ ≥ d₁ + d₂`. -/
theorem stage2_tie_strong (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : d₁ + d₂ ≤ τ) :
    IsBest φ₁ φ₂ d₁ d₂ τ t ↔ t = best₁ φ₁ φ₂ d₁ d₂ τ := by
  have b := best₁_mem h1 h2 h3 h4 hτ hh.le
  constructor
  · intro h
    have a := tie_strong_val h1 h2 h3 h4 hτ hh hs h
    rw [← tie_strong_val h1 h2 h3 h4 hτ hh hs b] at a
    exact (div_left_inj₀ h3.ne').mp a
  · rintro rfl
    exact b

/-- If both games are equally attractive and `τ < d₁ + d₂`, the best splits are those within both
budgets. -/
theorem stage2_tie_weak (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : τ < d₁ + d₂) :
    IsBest φ₁ φ₂ d₁ d₂ τ t ↔ 0 ≤ t ∧ t ≤ τ ∧ t ≤ d₁ ∧ τ - t ≤ d₂ := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.tie_weak h1 h2 h3 h4 hτ hh hs.le⟩
  · rintro ⟨a, b, c, d⟩
    have hb := best₁_mem h1 h2 h3 h4 hτ hh.le
    obtain ⟨c', d'⟩ := hb.tie_weak h1 h2 h3 h4 hτ hh hs.le
    refine ⟨a, b, fun u h0 h1' => ?_⟩
    rw [tie (τ := τ) h3 h4 hh c d c' d' (by ring) (by ring)]
    exact hb.2.2 u h0 h1'

end stage2

/-! ### Stage 1: the transfers. -/

section stage1
variable {φ₁ φ₂ c₁ c₂ τ : ℝ} {T : ℝ → ℝ → ℝ} {x y : ℝ}

/-- The transfers of Theorem 5, cases (i) to (iv). Where `T` appears, both games are equally
attractive and the TO has to choose game 2 first. -/
def Transfer (φ₁ φ₂ c₁ c₂ τ : ℝ) (T : ℝ → ℝ → ℝ) (x : ℝ) : Prop :=
  -- (i)
  ((c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁)) ≤ τ ∧
    x = max 0 ((c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂)))) ∨
  -- (ii)
  (((c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) < τ ∧ τ < (c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁))) ∧
    x = max 0 ((φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
      (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2)))) ∨
  -- (iii)
  ((φ₂ ≤ φ₁ ∧ φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ ∧ τ ≤ (c₁ + c₂) / 2) ∧
    x = rbar φ₁ φ₂ c₁ c₂ ∧ T x 0 = τ - min τ (c₂ + x)) ∨
  -- (iv)
  ((τ ≤ (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) ∧
      ¬ (φ₂ ≤ φ₁ ∧ φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ ∧ τ ≤ (c₁ + c₂) / 2)) ∧
    ((0 ≤ x ∧ x < rbar φ₁ φ₂ c₁ c₂ ∧ φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - x) * (c₂ + x)) ∨
      (x = rbar φ₁ φ₂ c₁ c₂ ∧ φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - x) * (c₂ + x) ∧ T x 0 = 0) ∨
      (x = 0 ∧ ∀ r, 0 ≤ r → r < rbar φ₁ φ₂ c₁ c₂ → φ₂ * (c₁ - r) * (c₂ + r) < φ₁ * τ ^ 2)))

lemma threshold (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) :
    (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) < (c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁)) := by
  have hC : 0 < (c₁ + c₂) / 2 := by positivity
  refine mul_lt_mul_of_pos_left ?_ hC
  have a : √(φ₂ / φ₁) < √((φ₁ + φ₂) / φ₁) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact div_lt_div_of_pos_right (by linarith) h1
  have b : 0 ≤ √(φ₂ / φ₁) := Real.sqrt_nonneg _
  exact max_lt (by linarith) (by linarith)

/-- **Theorem 5.** Let the TO play a best split after all transfers. If game 2 is the more
attractive one, the equilibrium transfers are `y = 0` and the `x` of cases (i) to (iv). -/
theorem theorem5 (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ y = 0 ∧ Transfer φ₁ φ₂ c₁ c₂ τ T x := by
  have hth := threshold h1 h2 hc1 hc2
  have hC : 0 < (c₁ + c₂) / 2 := by positivity
  have hm : (c₁ + c₂) / 2 ≤ (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) :=
    le_mul_of_one_le_right hC.le (le_max_left _ _)
  unfold Transfer
  rcases le_or_gt ((c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁))) τ with ha | ha
  · rw [case_i h1 h2 hc1 hc2 hτ hκ hT ha]
    refine and_congr_right fun _ => ⟨fun h => Or.inl ⟨ha, h⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨⟨_, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩)
    · exact h
    all_goals exact absurd h (by linarith)
  rcases lt_or_ge ((c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁)) τ with hb | hb
  · rw [case_ii h1 h2 hc1 hc2 hτ hκ hT hb ha]
    refine and_congr_right fun _ => ⟨fun h => Or.inr (Or.inl ⟨⟨hb, ha⟩, h⟩), ?_⟩
    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨⟨_, _, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩)
    · exact absurd h (by linarith)
    · exact h
    all_goals exact absurd h (by linarith)
  by_cases hc : φ₂ ≤ φ₁ ∧ φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ ∧ τ ≤ (c₁ + c₂) / 2
  · rw [case_iii h1 h2 hc1 hc2 hτ hκ hT hc.2.1 hc.2.2]
    refine and_congr_right fun _ => ⟨fun h => Or.inr (Or.inr (Or.inl ⟨hc, h⟩)), ?_⟩
    rintro (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨_, h⟩ | ⟨⟨_, h⟩, _⟩)
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
    · exact h
    · exact absurd hc h
  · rw [case_iv h1 h2 hc1 hc2 hτ hκ hT hb hc]
    refine and_congr_right fun _ => ⟨fun h => Or.inr (Or.inr (Or.inr ⟨⟨hb, hc⟩, h⟩)), ?_⟩
    rintro (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
    · exact absurd h hc
    · exact h

/-- Both agencies can be exchanged. -/
lemma Equilibrium.swap_iff :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      Equilibrium φ₂ φ₁ c₂ c₁ τ (fun a b => τ - T b a) y x := by
  have e1 : ∀ a b, esa φ₁ c₁ T a b = ict φ₁ c₁ τ (fun a b => τ - T b a) b a := by
    intro a b
    unfold esa ict
    rw [sub_sub_cancel, show c₁ - (a - b) = c₁ + (b - a) by ring]
  have e2 : ∀ a b, ict φ₂ c₂ τ T a b = esa φ₂ c₂ (fun a b => τ - T b a) b a := by
    intro a b
    unfold esa ict
    rw [show c₂ + (a - b) = c₂ - (b - a) by ring]
  unfold Equilibrium
  simp only [e1, e2]
  tauto

lemma Plays.swap (hT : Plays φ₁ φ₂ c₁ c₂ τ T) :
    Plays φ₂ φ₁ c₂ c₁ τ (fun a b => τ - T b a) := by
  intro a b ha ha' hb hb'
  have := (hT b a hb hb' ha ha').swap
  rwa [show c₂ + (b - a) = c₂ - (a - b) by ring, show c₁ - (b - a) = c₁ + (a - b) by ring] at this

/-- **Theorem 5 with the players interchanged.** -/
theorem theorem5_swap (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₂ / c₂ < φ₁ / c₁) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      x = 0 ∧ Transfer φ₂ φ₁ c₂ c₁ τ (fun a b => τ - T b a) y := by
  rw [Equilibrium.swap_iff, theorem5 h2 h1 hc2 hc1 hτ hκ hT.swap]

/-- **Theorem 5, both games equally attractive.** No budget exchange is performed. -/
theorem theorem5_tie (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ = φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = 0 ∧ y = 0 := by
  have hR : rbar φ₁ φ₂ c₁ c₂ = 0 :=
    ((tie_iff (c₁ := c₁) (c₂ := c₂) (r := 0) h1 h2 (by linarith) (by linarith)).mp
      (by simpa using hκ)).symm
  constructor
  · intro hE
    have hx := hE.1.1
    have hy := hE.1.2.2.1
    rcases hx.lt_or_eq with hx | hx
    · have a := not_beyond h1 h2 hτ hT hE hx
      have hyp : 0 < y := by linarith
      have b := not_back h1 h2 hτ hT hE hyp
      exact (not_both h1 h2 hc1 hc2 hτ hT hE hx hyp (le_antisymm a b)).elim
    · rcases hy.lt_or_eq with hy | hy
      · have b := not_back h1 h2 hτ hT hE hy
        linarith
      · exact ⟨hx.symm, hy.symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [equilibrium_iff h1 h2]
    have t := at_tie h1 h2 hτ hT le_rfl hc1 le_rfl hc2 (by rw [hR]; ring)
    refine ⟨⟨le_rfl, hc1, le_rfl, hc2⟩, fun x' a b => ?_, fun y' a b => ?_⟩
    · rcases a.lt_or_eq with a | a
      · rw [(after h1 h2 hτ hT a.le b le_rfl hc2 (by linarith)).1]
        refine t.1.2.trans (hot_lt h2 h1 (by linarith) (by linarith) hτ (by ring) (by linarith)
          (by simpa using hκ.ge)).le
      · rw [← a]
    · rcases a.lt_or_eq with a | a
      · rw [(before h1 h2 hτ hT le_rfl hc1 a.le b (by linarith)).2]
        refine t.2.2.trans (hot_lt h1 h2 (by linarith) (by linarith) hτ (by ring) (by linarith)
          (by simpa using hκ.le)).le
      · rw [← a]

/-! ### An equilibrium exists. -/

/-- A TO strategy: Eq. 19, and game 2 first at a tie. -/
noncomputable def play (φ₁ φ₂ c₁ c₂ τ x y : ℝ) : ℝ :=
  if φ₁ / (c₁ - (x - y)) ≤ φ₂ / (c₂ + (x - y)) then
    best₁ φ₁ φ₂ (c₁ - (x - y)) (c₂ + (x - y)) τ
  else τ - best₁ φ₂ φ₁ (c₂ + (x - y)) (c₁ - (x - y)) τ

lemma play_plays (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ) :
    Plays φ₁ φ₂ c₁ c₂ τ (play φ₁ φ₂ c₁ c₂ τ) := by
  intro x y hx hx' hy hy'
  unfold play
  split_ifs with h
  · exact best₁_mem h1 h2 (by linarith) (by linarith) hτ h
  · exact (best₁_mem h2 h1 (by linarith) (by linarith) hτ (not_le.mp h).le).swap

/-- At the tie point this strategy attacks game 2 first. -/
lemma play_tie (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hs : τ ≤ c₁ + c₂) :
    play φ₁ φ₂ c₁ c₂ τ (rbar φ₁ φ₂ c₁ c₂) 0 = τ - min τ (c₂ + rbar φ₁ φ₂ c₁ c₂) := by
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have hR2 := neg_lt_rbar h1 h2 hc1 hc2
  have p1 : 0 < c₁ - rbar φ₁ φ₂ c₁ c₂ := by linarith
  have p2 : 0 < c₂ + rbar φ₁ φ₂ c₁ c₂ := by linarith
  have t := (tie_iff (c₁ := c₁) (c₂ := c₂) h1 h2 p1 p2).mpr rfl
  unfold play
  rw [sub_zero, ite_eq_left t.le]
  exact (tie_first h1 h2 p1 p2 t (by linarith)).mp (best₁_div h1 h2 p1 p2 hτ)

theorem exists_transfer (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ) :
    ∃ x, Transfer φ₁ φ₂ c₁ c₂ τ (play φ₁ φ₂ c₁ c₂ τ) x := by
  have hC : 0 < (c₁ + c₂) / 2 := by positivity
  unfold Transfer
  rcases le_or_gt ((c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁))) τ with ha | ha
  · exact ⟨_, Or.inl ⟨ha, rfl⟩⟩
  rcases lt_or_ge ((c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁)) τ with hb | hb
  · exact ⟨_, Or.inr (Or.inl ⟨⟨hb, ha⟩, rfl⟩)⟩
  by_cases hc : φ₂ ≤ φ₁ ∧ φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ ∧ τ ≤ (c₁ + c₂) / 2
  · refine ⟨rbar φ₁ φ₂ c₁ c₂, Or.inr (Or.inr (Or.inl ⟨hc, rfl, ?_⟩))⟩
    exact play_tie h1 h2 hc1 hc2 hτ (by linarith [hc.2.2])
  · by_cases hex : ∃ r, 0 ≤ r ∧ r < rbar φ₁ φ₂ c₁ c₂ ∧ φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - r) * (c₂ + r)
    · obtain ⟨r, hr⟩ := hex
      exact ⟨r, Or.inr (Or.inr (Or.inr ⟨⟨hb, hc⟩, Or.inl hr⟩))⟩
    · push Not at hex
      exact ⟨0, Or.inr (Or.inr (Or.inr ⟨⟨hb, hc⟩, Or.inr (Or.inr ⟨rfl, hex⟩)⟩))⟩

/-- **The game has an SPNE**, for all budgets and game values. -/
theorem spne_exists (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ) :
    ∃ T x y, Plays φ₁ φ₂ c₁ c₂ τ T ∧ Equilibrium φ₁ φ₂ c₁ c₂ τ T x y := by
  rcases lt_trichotomy (φ₁ / c₁) (φ₂ / c₂) with h | h | h
  · obtain ⟨x, hx⟩ := exists_transfer h1 h2 hc1 hc2 hτ
    have hp := play_plays (c₁ := c₁) (c₂ := c₂) h1 h2 hτ
    exact ⟨_, x, 0, hp, (theorem5 h1 h2 hc1 hc2 hτ h hp).mpr ⟨rfl, hx⟩⟩
  · have hp := play_plays (c₁ := c₁) (c₂ := c₂) h1 h2 hτ
    exact ⟨_, 0, 0, hp, (theorem5_tie h1 h2 hc1 hc2 hτ h hp).mpr ⟨rfl, rfl⟩⟩
  · obtain ⟨y, hy⟩ := exists_transfer h2 h1 hc2 hc1 hτ
    have hp := play_plays (c₁ := c₂) (c₂ := c₁) h2 h1 hτ
    exact ⟨_, 0, y, hp.swap, Equilibrium.swap_iff.mp
      ((theorem5 h2 h1 hc2 hc1 hτ h hp).mpr ⟨rfl, hy⟩)⟩

/-! ### Nobody is worse off. -/

lemma receiver_gains (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hx : 0 < x)
    (hxR : x ≤ rbar φ₁ φ₂ c₁ c₂) : ict φ₂ c₂ τ T 0 0 < ict φ₂ c₂ τ T x 0 := by
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  unfold ict
  rw [agency_eq (by linarith), agency_eq (by linarith)]
  refine mul_lt_mul_of_pos_left (keep_lt ?_) h2
  rw [(before h1 h2 hτ hT le_rfl hc1 le_rfl hc2 (by linarith)).2]
  have w : (τ - T x 0) / (c₂ + (x - 0)) ≤ hot φ₁ φ₂ (c₁ - (x - 0)) (c₂ + (x - 0)) τ := by
    rcases hxR.lt_or_eq with b | b
    · exact (before h1 h2 hτ hT hx.le (by linarith) le_rfl hc2 (by linarith)).2.le
    · exact (at_tie h1 h2 hτ hT hx.le (by linarith) le_rfl hc2 (by linarith)).2.2
  refine w.trans_lt (hot_lt h1 h2 (by linarith) (by linarith) hτ (by ring) (by linarith) ?_)
  rcases hxR.lt_or_eq with b | b
  · exact ((hot_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith)).le
  · exact ((tie_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith)).le

/-- **No agency is worse off** than without transfers, and the receiver of a transfer gains. -/
theorem nobody_worse (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hE : Equilibrium φ₁ φ₂ c₁ c₂ τ T x y) :
    esa φ₁ c₁ T 0 0 ≤ esa φ₁ c₁ T x y ∧ ict φ₂ c₂ τ T 0 0 ≤ ict φ₂ c₂ τ T x y ∧
      (0 < x → ict φ₂ c₂ τ T 0 0 < ict φ₂ c₂ τ T x y) := by
  obtain ⟨rfl, ⟨hx, hxR, _⟩, _⟩ := (core h1 h2 hc1 hc2 hτ hκ hT).mp hE
  refine ⟨hE.2.1 0 le_rfl hc1, ?_, fun h => receiver_gains h1 h2 hc1 hc2 hτ hκ hT h hxR⟩
  rcases hx.lt_or_eq with h | h
  · exact (receiver_gains h1 h2 hc1 hc2 hτ hκ hT h hxR).le
  · rw [← h]

end stage1
end Scdg
