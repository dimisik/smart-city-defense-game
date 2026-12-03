import Mathlib
import Scdg.Split

/-!
The TO's best split, seen by the agencies.

`keep u` is the share of its game that an agency keeps when the TO attacks it with `u` times
its own budget.  It falls with `u`, so comparing payoffs is comparing attacks.  `cold` and `hot`
are these attacks on the less and the more attractive game.  `tie_weak` and `tie_strong` describe
the best splits when both games are equally attractive.
-/

namespace Scdg

/-- Share of a game that the agency keeps if the TO's budget is `u` times its own. -/
noncomputable def keep (u : ℝ) : ℝ := if u ≤ 1 then 1 - u / 2 else 1 / (2 * u)

lemma keep_lt {u v : ℝ} (h : u < v) : keep v < keep u := by
  unfold keep
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · push Not at h1
    have hv : 0 < v := by linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · push Not at h1 h2
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

lemma keep_le_iff {u v : ℝ} : keep v ≤ keep u ↔ u ≤ v := by
  constructor
  · intro h
    by_contra hc
    exact absurd (keep_lt (not_le.mp hc)) (not_lt.mpr h)
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (keep_lt h).le
    · rw [h]

lemma agency_eq {φ d x : ℝ} (hd : 0 < d) : φ - UT φ d x = φ * keep (x / d) := by
  unfold UT keep
  by_cases h : x ≤ d
  · rw [ite_eq_left h, ite_eq_left ((div_le_one hd).mpr h)]
    field_simp
  · have h' := not_le.mp h
    rw [ite_eq_right h, ite_eq_right (not_le.mpr ((one_lt_div hd).mpr h'))]
    have : 0 < x := hd.trans h'
    field_simp
    ring

/-- A split `t` on game 1 (and `τ - t` on game 2) is optimal for the TO. -/
def IsBest (φ₁ φ₂ d₁ d₂ τ t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ τ ∧ ∀ u, 0 ≤ u → u ≤ τ →
    total φ₁ φ₂ d₁ d₂ u (τ - u) ≤ total φ₁ φ₂ d₁ d₂ t (τ - t)

lemma total_swap (φ₁ φ₂ d₁ d₂ a b : ℝ) : total φ₁ φ₂ d₁ d₂ a b = total φ₂ φ₁ d₂ d₁ b a := by
  unfold total; ring

lemma IsBest.swap {φ₁ φ₂ d₁ d₂ τ t : ℝ} (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    IsBest φ₂ φ₁ d₂ d₁ τ (τ - t) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by linarith, by linarith, fun u hu0 hu1 => ?_⟩
  have := h2 (τ - u) (by linarith) (by linarith)
  rw [total_swap φ₂ φ₁, total_swap φ₂ φ₁]
  simpa using this

section
variable {φ₁ φ₂ d₁ d₂ τ t : ℝ}

/-- Attack on the colder game 1, relative to `d₁`. -/
noncomputable def cold (φ₁ φ₂ d₁ d₂ τ : ℝ) : ℝ :=
  max 0 (min ((τ - δ φ₁ φ₂ d₁ d₂) / d₁) (τ / (d₁ + δ φ₁ φ₂ d₁ d₂)))

/-- Attack on the hotter game 2, relative to `d₂`. -/
noncomputable def hot (φ₁ φ₂ d₁ d₂ τ : ℝ) : ℝ :=
  max (min (τ / d₂) (δ φ₁ φ₂ d₁ d₂ / d₂)) (τ * δ φ₁ φ₂ d₁ d₂ / ((d₁ + δ φ₁ φ₂ d₁ d₂) * d₂))

lemma best₁_div (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ) :
    best₁ φ₁ φ₂ d₁ d₂ τ / d₁ = cold φ₁ φ₂ d₁ d₂ τ := by
  have hD := δ_pos h1 h2 h3 h4
  unfold best₁ cold
  rw [σ_eq h1 h2 h3 h4]
  set D := δ φ₁ φ₂ d₁ d₂
  split_ifs with c1 c2
  · rw [zero_div]
    symm
    apply max_eq_left
    apply min_le_iff.mpr
    left
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
  · push Not at c1
    have e : (τ - D) / d₁ ≤ τ / (d₁ + D) := by
      rw [div_le_div_iff₀ h3 (by positivity)]
      nlinarith
    rw [min_eq_left e, max_eq_right]
    exact div_nonneg (by linarith) h3.le
  · push Not at c1 c2
    have e : τ / (d₁ + D) ≤ (τ - D) / d₁ := by
      rw [div_le_div_iff₀ (by positivity) h3]
      nlinarith
    rw [min_eq_right e, max_eq_right (by positivity)]
    field_simp

lemma best₁_div' (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ) :
    (τ - best₁ φ₁ φ₂ d₁ d₂ τ) / d₂ = hot φ₁ φ₂ d₁ d₂ τ := by
  have hD := δ_pos h1 h2 h3 h4
  unfold best₁ hot
  rw [σ_eq h1 h2 h3 h4]
  set D := δ φ₁ φ₂ d₁ d₂
  split_ifs with c1 c2
  · rw [sub_zero, min_eq_left (by gcongr), max_eq_left]
    rw [div_le_div_iff₀ (by positivity) h4]
    have : 0 < τ * d₂ := by positivity
    nlinarith [mul_pos (mul_pos hτ h4) h3]
  · push Not at c1
    rw [min_eq_right (by gcongr), max_eq_left]
    · congr 1; ring
    rw [div_le_div_iff₀ (by positivity) h4]
    have := mul_le_mul_of_nonneg_right c2 (mul_pos hD h4).le
    nlinarith
  · push Not at c1 c2
    rw [min_eq_right (by gcongr), max_eq_right]
    · field_simp
      ring
    rw [div_le_div_iff₀ h4 (by positivity)]
    have := mul_le_mul_of_nonneg_right c2.le (mul_pos hD h4).le
    nlinarith

lemma best₁_mem (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ ≤ φ₂ / d₂) : IsBest φ₁ φ₂ d₁ d₂ τ (best₁ φ₁ φ₂ d₁ d₂ τ) := by
  obtain ⟨a, b, _⟩ := slopes h1 h2 h3 h4 hτ hh
  exact ⟨a, b, fun u h0 h1' => best_split h1 h2 h3 h4 hτ hh h0 (by linarith) (by ring)⟩

/-- Without a tie the TO has one best split, and it attacks as `cold` and `hot` say. -/
lemma IsBest.eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ < φ₂ / d₂) (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    t / d₁ = cold φ₁ φ₂ d₁ d₂ τ ∧ (τ - t) / d₂ = hot φ₁ φ₂ d₁ d₂ τ := by
  have e : t = best₁ φ₁ φ₂ d₁ d₂ τ := by
    by_contra hne
    obtain ⟨a, b, _⟩ := slopes h1 h2 h3 h4 hτ hh.le
    have l := best_split_unique h1 h2 h3 h4 hτ hh h.1 (by linarith [h.2.1] : 0 ≤ τ - t) (by ring) hne
    have g := h.2.2 _ a b
    linarith
  rw [e]
  exact ⟨best₁_div h1 h2 h3 h4 hτ, best₁_div' h1 h2 h3 h4 hτ⟩

/-- In a linear payoff region the TO gets `φ / (2 d)` per unit, and less beyond it. -/
lemma UT_le {φ d x : ℝ} (hφ : 0 < φ) (hd : 0 < d) : UT φ d x ≤ φ / d * x / 2 := by
  unfold UT
  split_ifs with c
  · apply le_of_eq; field_simp
  · push Not at c
    have hx : 0 < x := hd.trans c
    rw [← sub_nonneg]
    have e : φ / d * x / 2 - (φ - φ * d / (2 * x)) = φ * (x - d) ^ 2 / (2 * d * x) := by
      field_simp; ring
    rw [e]; positivity

lemma UT_lt {φ d x : ℝ} (hφ : 0 < φ) (hd : 0 < d) (c : d < x) : UT φ d x < φ / d * x / 2 := by
  unfold UT
  rw [ite_eq_right (not_le.mpr c)]
  have hx : 0 < x := hd.trans c
  rw [← sub_pos]
  have e : φ / d * x / 2 - (φ - φ * d / (2 * x)) = φ * (x - d) ^ 2 / (2 * d * x) := by
    field_simp; ring
  have : 0 < (x - d) ^ 2 := by
    have : x - d ≠ 0 := by linarith
    positivity
  rw [e]; positivity

lemma UT_eq {φ d x : ℝ} (c : x ≤ d) : UT φ d x = φ / d * x / 2 := by
  unfold UT; rw [ite_eq_left c, ← div_mul_eq_mul_div, div_mul_eq_div_div_swap]; ring

/-- At a tie and with `τ ≤ d₁ + d₂`, best splits stay within both budgets. -/
lemma IsBest.tie_weak (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : τ ≤ d₁ + d₂) (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    t ≤ d₁ ∧ τ - t ≤ d₂ := by
  -- a split that stays within both budgets
  have key : φ₂ / d₂ * τ / 2 ≤ total φ₁ φ₂ d₁ d₂ t (τ - t) := by
    have hu : total φ₁ φ₂ d₁ d₂ (min τ d₁) (τ - min τ d₁) = φ₂ / d₂ * τ / 2 := by
      have a2 : τ - min τ d₁ ≤ d₂ := by
        rcases min_cases τ d₁ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
      unfold total
      rw [UT_eq (min_le_right _ _), UT_eq a2, hh]; ring
    rw [← hu]
    exact h.2.2 _ (le_min hτ.le h3.le) (min_le_left _ _)
  unfold total at key
  have l1 := UT_le (x := t) h1 h3
  have l2 := UT_le (x := τ - t) h2 h4
  rw [hh] at l1
  constructor
  · by_contra c
    have := UT_lt h1 h3 (not_le.mp c)
    rw [hh] at this
    nlinarith
  · by_contra c
    have := UT_lt h2 h4 (not_le.mp c)
    nlinarith

/-- At a tie and with `τ > d₁ + d₂`, the only best split is proportional to the budgets. -/
lemma IsBest.tie_strong (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : d₁ + d₂ < τ) (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    t / d₁ = τ / (d₁ + d₂) ∧ (τ - t) / d₂ = τ / (d₁ + d₂) := by
  have hC : 0 < d₁ + d₂ := by positivity
  set a := τ * d₁ / (d₁ + d₂) with ha
  have ha2 : τ - a = τ * d₂ / (d₁ + d₂) := by rw [ha]; field_simp; ring
  have a1 : d₁ < a := by rw [ha, lt_div_iff₀ hC]; nlinarith
  have a2 : d₂ < τ - a := by rw [ha2, lt_div_iff₀ hC]; nlinarith
  have e : t = a := by
    by_contra hne
    have l1 := tangent_strict h1 h3 h.1 a1 hne
    have l2 := tangent (a := τ - a) h2 h4 (by linarith [h.2.1] : 0 ≤ τ - t)
    have sl : slope φ₁ d₁ a = slope φ₂ d₂ (τ - a) := by
      unfold slope
      rw [ite_eq_right (not_le.mpr a1), ite_eq_right (not_le.mpr a2), ha2, ha]
      have hh' : φ₁ * d₂ = φ₂ * d₁ := (div_eq_div_iff h3.ne' h4.ne').mp hh
      field_simp
      linarith
    have g := h.2.2 a (by linarith) (by linarith)
    unfold total at g
    rw [← sl] at l2
    nlinarith
  rw [e, ha2, ha]
  constructor <;> field_simp

end
end Scdg
