import Mathlib
import Scdg.Response
import Scdg.Compare

/-!
Rewrites the attacks `cold` and `hot` as the functions `vq` and `wq` of `Compare`, and
collects what happens when both games are equally attractive.
-/

namespace Scdg

section link
variable {φ₁ φ₂ d₁ d₂ e₁ e₂ τ t : ℝ}

lemma σ_pos (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) : 0 < σ φ₁ φ₂ d₁ d₂ :=
  Real.sqrt_pos.mpr (by positivity)

lemma σ_sq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    σ φ₁ φ₂ d₁ d₂ ^ 2 = φ₂ * d₂ / (φ₁ * d₁) := by
  unfold σ; rw [Real.sq_sqrt (by positivity)]

lemma σ_lt (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h4 : 0 < d₂) (h3' : 0 < e₁)
    (hd : e₁ < d₁) (he : d₂ < e₂) : σ φ₁ φ₂ d₁ d₂ < σ φ₁ φ₂ e₁ e₂ := by
  have h3 : 0 < d₁ := h3'.trans hd
  unfold σ
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : d₂ * e₁ < e₂ * d₁ := by nlinarith
  nlinarith [mul_pos h1 h2]

lemma σ_eq_of_sq (h1 : 0 < φ₁) (_h2 : 0 < φ₂) (h3 : 0 < d₁) (_h4 : 0 < d₂) {b : ℝ} (hb : 0 < b)
    (h : φ₂ * d₂ = b ^ 2 * (φ₁ * d₁)) : σ φ₁ φ₂ d₁ d₂ = b := by
  unfold σ
  rw [h, mul_div_assoc, div_self (by positivity), mul_one, Real.sqrt_sq hb.le]

lemma δ_eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    δ φ₁ φ₂ d₁ d₂ = σ φ₁ φ₂ d₁ d₂ * d₁ := by
  rw [σ_eq h1 h2 h3 h4]; field_simp

lemma ratio_eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    ratio (τ / (d₁ + d₂)) (φ₂ / φ₁) (σ φ₁ φ₂ d₁ d₂) = τ / d₁ := by
  unfold ratio
  rw [σ_sq h1 h2 h3 h4]
  field_simp

lemma cold_eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    cold φ₁ φ₂ d₁ d₂ τ = vq (τ / (d₁ + d₂)) (φ₂ / φ₁) (σ φ₁ φ₂ d₁ d₂) := by
  have hσ := σ_pos h1 h2 h3 h4
  unfold cold vq
  rw [ratio_eq h1 h2 h3 h4, δ_eq h1 h2 h3 h4]
  congr 2
  · field_simp
  · field_simp

lemma hot_eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    hot φ₁ φ₂ d₁ d₂ τ = wq (τ / (d₁ + d₂)) (φ₂ / φ₁) (σ φ₁ φ₂ d₁ d₂) := by
  have hσ := σ_pos h1 h2 h3 h4
  have hsq := σ_sq h1 h2 h3 h4
  unfold hot wq
  rw [ratio_eq h1 h2 h3 h4, δ_eq h1 h2 h3 h4]
  set q := σ φ₁ φ₂ d₁ d₂
  have p : 0 ≤ φ₂ / φ₁ / q := by positivity
  have k : φ₂ / φ₁ / q = q * d₁ / d₂ := by
    rw [div_div, div_eq_div_iff (by positivity) h4.ne']
    have : q ^ 2 * (φ₁ * d₁) = φ₂ * d₂ := by rw [hsq]; field_simp
    nlinarith
  rw [mul_max_of_nonneg _ _ p, mul_min_of_nonneg _ _ p, mul_one, k]
  congr 2
  · field_simp
  · field_simp

/-- A transfer that leaves game 2 the hotter one lowers the attack on the receiver. -/
lemma hot_lt (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h4 : 0 < d₂) (h3' : 0 < e₁) (hτ : 0 < τ)
    (hC : d₁ + d₂ = e₁ + e₂) (hd : e₁ < d₁) (hh : φ₁ / e₁ ≤ φ₂ / e₂) :
    hot φ₁ φ₂ e₁ e₂ τ < hot φ₁ φ₂ d₁ d₂ τ := by
  have h3 : 0 < d₁ := h3'.trans hd
  have h4' : 0 < e₂ := by linarith
  rw [hot_eq h1 h2 h3 h4, hot_eq h1 h2 h3' h4', hC]
  refine wq_anti (by positivity) (by positivity) (σ_pos h1 h2 h3 h4)
    (σ_lt h1 h2 h4 h3' hd (by linarith)) ?_
  -- `σ ≤ φ₂ / φ₁` is the same as game 2 being at least as hot
  have hh' := (div_le_div_iff₀ h3' h4').mp hh
  unfold σ
  rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
  have e : (φ₂ / φ₁) ^ 2 * (φ₁ * e₁) = φ₂ * (φ₂ * e₁) / φ₁ := by field_simp
  rw [e, le_div_iff₀ h1]
  nlinarith

lemma σ_lt_ratio (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (hh : φ₁ / d₁ < φ₂ / d₂) : σ φ₁ φ₂ d₁ d₂ < φ₂ / φ₁ := by
  have hh' := (div_lt_div_iff₀ h3 h4).mp hh
  unfold σ
  rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
  have e : (φ₂ / φ₁) ^ 2 * (φ₁ * d₁) = φ₂ * (φ₂ * d₁) / φ₁ := by field_simp
  rw [e, lt_div_iff₀ h1]
  nlinarith

lemma σ_tie (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (hh : φ₁ / d₁ = φ₂ / d₂) : σ φ₁ φ₂ d₁ d₂ = φ₂ / φ₁ := by
  have hh' := (div_eq_div_iff h3.ne' h4.ne').mp hh
  apply σ_eq_of_sq h1 h2 h3 h4 (by positivity)
  field_simp
  linarith

lemma δ_tie (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (hh : φ₁ / d₁ = φ₂ / d₂) : δ φ₁ φ₂ d₁ d₂ = d₂ := by
  have hh' := (div_eq_div_iff h3.ne' h4.ne').mp hh
  rw [δ_eq h1 h2 h3 h4, σ_tie h1 h2 h3 h4 hh]
  field_simp
  linarith

lemma cold_lt_of_hot (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ < φ₂ / d₂) : cold φ₁ φ₂ d₁ d₂ τ < τ / (d₁ + d₂) := by
  rw [cold_eq h1 h2 h3 h4]
  exact vq_lt_of_strong (by positivity) (by positivity) (σ_pos h1 h2 h3 h4)
    (σ_lt_ratio h1 h2 h3 h4 hh)

/-- At a tie the attack on game 1 lies between the two one-sided values. -/
lemma IsBest.tie_bounds (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    cold φ₁ φ₂ d₁ d₂ τ ≤ t / d₁ ∧ t / d₁ ≤ hot φ₂ φ₁ d₂ d₁ τ := by
  unfold cold hot
  rw [δ_tie h1 h2 h3 h4 hh, δ_tie h2 h1 h4 h3 hh.symm]
  rcases le_or_gt τ (d₁ + d₂) with hs | hs
  · obtain ⟨b1, b2⟩ := h.tie_weak h1 h2 h3 h4 hτ hh hs
    constructor
    · refine max_le (div_nonneg h.1 h3.le) ((min_le_left _ _).trans ?_)
      exact div_le_div_of_nonneg_right (by linarith) h3.le
    · refine le_max_of_le_left (le_min ?_ ?_)
      · exact div_le_div_of_nonneg_right h.2.1 h3.le
      · exact div_le_div_of_nonneg_right b1 h3.le
  · obtain ⟨b1, _⟩ := h.tie_strong h1 h2 h3 h4 hτ hh hs
    rw [b1]
    constructor
    · exact max_le (by positivity) (min_le_right _ _)
    · apply le_max_of_le_right
      apply le_of_eq
      field_simp
      ring

/-- At a tie and with `τ ≤ d₁ + d₂`: the attack on game 1 is smallest iff game 2 comes first. -/
lemma tie_first (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : τ ≤ d₁ + d₂) :
    t / d₁ = cold φ₁ φ₂ d₁ d₂ τ ↔ t = τ - min τ d₂ := by
  have e : cold φ₁ φ₂ d₁ d₂ τ = (τ - min τ d₂) / d₁ := by
    unfold cold
    rw [δ_tie h1 h2 h3 h4 hh]
    have : (τ - d₂) / d₁ ≤ τ / (d₁ + d₂) := by
      rw [div_le_div_iff₀ h3 (by positivity)]; nlinarith
    rw [min_eq_left this]
    rcases le_or_gt τ d₂ with c | c
    · rw [min_eq_left c, sub_self, zero_div]
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le)
    · rw [min_eq_right c.le]
      exact max_eq_right (div_nonneg (by linarith) h3.le)
  rw [e, div_left_inj₀ h3.ne']

/-- At a tie and with `τ < d₁ + d₂`, the TO cannot attack both games last. -/
lemma tie_gap (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : τ < d₁ + d₂) (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    cold φ₁ φ₂ d₁ d₂ τ < t / d₁ ∨ cold φ₂ φ₁ d₂ d₁ τ < (τ - t) / d₂ := by
  by_contra hc
  push Not at hc
  have a := le_antisymm hc.1 (h.tie_bounds h1 h2 h3 h4 hτ hh).1
  have b := le_antisymm hc.2 (h.swap.tie_bounds h2 h1 h4 h3 hτ hh.symm).1
  rw [tie_first h1 h2 h3 h4 hh hs.le] at a
  rw [tie_first h2 h1 h4 h3 hh.symm (by linarith)] at b
  rcases min_cases τ d₂ with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases min_cases τ d₁ with ⟨y, _⟩ | ⟨y, _⟩ <;>
    rw [x] at a <;> rw [y] at b <;> linarith

lemma tie_strong_val (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hh : φ₁ / d₁ = φ₂ / d₂) (hs : d₁ + d₂ ≤ τ) (h : IsBest φ₁ φ₂ d₁ d₂ τ t) :
    t / d₁ = τ / (d₁ + d₂) := by
  rcases hs.lt_or_eq with hs | hs
  · exact (h.tie_strong h1 h2 h3 h4 hτ hh hs).1
  · obtain ⟨b1, b2⟩ := h.tie_weak h1 h2 h3 h4 hτ hh hs.ge
    have : t = d₁ := by linarith
    rw [this, ← hs, div_self h3.ne', div_self (by positivity)]

/-- The donor is not attacked iff `φ₁ τ² ≤ φ₂ d₁ d₂`. -/
lemma cold_eq_zero (h1 : 0 < φ₁) (h3 : 0 < d₁) (hτ : 0 < τ) :
    cold φ₁ φ₂ d₁ d₂ τ = 0 ↔ φ₁ * τ ^ 2 ≤ φ₂ * d₁ * d₂ := by
  have hD : 0 ≤ δ φ₁ φ₂ d₁ d₂ := Real.sqrt_nonneg _
  have k : τ ≤ δ φ₁ φ₂ d₁ d₂ ↔ φ₁ * τ ^ 2 ≤ φ₂ * d₁ * d₂ := by
    unfold δ
    rw [Real.le_sqrt' hτ, le_div_iff₀ h1, mul_comm]
  rw [← k]
  unfold cold
  rw [max_eq_left_iff, min_le_iff]
  have : 0 < τ / (d₁ + δ φ₁ φ₂ d₁ d₂) := by positivity
  constructor
  · rintro (h | h)
    · by_contra hc
      have : 0 < (τ - δ φ₁ φ₂ d₁ d₂) / d₁ := div_pos (by linarith) h3
      linarith
    · linarith
  · intro h
    exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le)

end link
end Scdg
