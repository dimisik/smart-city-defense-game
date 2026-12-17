import Mathlib
import Scdg.Theorem5

/-!
Theorems 2, 3 and 4 of the paper, as special cases of Theorem 5 (Step 6 of its proof).

The payoffs are those of Eq. 11 (many targets), as everywhere in the proof.  The lower bounds
`2 / |Θᵢ| < ...` in the statements of Theorems 2-4 then hold for every positive budget ratio, so
they are left out.  A condition `a / b < 1` on two budgets is written `a < b`.
-/

namespace Scdg

/-! ### Tools -/

section tools
variable {φ₁ φ₂ d₁ d₂ τ t : ℝ}

lemma isBest_swap_iff : IsBest φ₁ φ₂ d₁ d₂ τ t ↔ IsBest φ₂ φ₁ d₂ d₁ τ (τ - t) :=
  ⟨IsBest.swap, fun h => by simpa using h.swap⟩

/-- `σ` of the game with the agencies exchanged is `1 / σ`. -/
lemma σ_mul_swap (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    σ φ₁ φ₂ d₁ d₂ * σ φ₂ φ₁ d₂ d₁ = 1 := by
  unfold σ
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ φ₂ * d₂ / (φ₁ * d₁)),
    show φ₂ * d₂ / (φ₁ * d₁) * (φ₁ * d₁ / (φ₂ * d₂)) = 1 by field_simp, Real.sqrt_one]

/-- Game 2 is the more attractive one if `d₂ < δ`. -/
lemma hot_of_δ (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (h : d₂ < δ φ₁ φ₂ d₁ d₂) : φ₁ / d₁ < φ₂ / d₂ := by
  have e := δ_sq h1 h2 h3 h4
  rw [div_lt_div_iff₀ h3 h4]
  have : d₂ ^ 2 < δ φ₁ φ₂ d₁ d₂ ^ 2 := by nlinarith
  have : φ₁ * d₂ * d₂ < φ₂ * d₁ * d₂ := by nlinarith
  exact lt_of_mul_lt_mul_right this h4.le

/-- The TO's budget for game 1 in the third line of Eq. 19 exceeds `d₁`: then `τ > d₁ + δ`,
written without the square root. -/
lemma third₁ (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (a : d₁ < τ / (1 + σ φ₁ φ₂ d₁ d₂)) : d₁ < τ ∧ φ₂ * d₁ * d₂ < φ₁ * (τ - d₁) ^ 2 := by
  have hS := σ_pos h1 h2 h3 h4
  have hS2 := σ_sq h1 h2 h3 h4
  set S := σ φ₁ φ₂ d₁ d₂
  rw [lt_div_iff₀ (by positivity)] at a
  have e : S ^ 2 * (φ₁ * d₁) = φ₂ * d₂ := by rw [hS2]; field_simp
  have b : S * d₁ < τ - d₁ := by linarith
  have hSd : 0 < S * d₁ := by positivity
  have c : (S * d₁) ^ 2 < (τ - d₁) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 b) (by linarith : 0 < τ - d₁ + S * d₁)]
  refine ⟨by linarith, ?_⟩
  have : φ₁ * (S * d₁) ^ 2 = φ₂ * d₁ * d₂ := by
    calc φ₁ * (S * d₁) ^ 2 = S ^ 2 * (φ₁ * d₁) * d₁ := by ring
      _ = φ₂ * d₁ * d₂ := by rw [e]; ring
  nlinarith [mul_lt_mul_of_pos_left c h1]

/-- The same for game 2: its budget in the third line exceeds `d₂`. -/
lemma third₂ (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (a : d₂ < σ φ₁ φ₂ d₁ d₂ * τ / (1 + σ φ₁ φ₂ d₁ d₂)) :
    d₂ < τ ∧ φ₁ * d₁ * d₂ < φ₂ * (τ - d₂) ^ 2 := by
  have hS := σ_pos h1 h2 h3 h4
  have hS2 := σ_sq h1 h2 h3 h4
  set S := σ φ₁ φ₂ d₁ d₂
  rw [lt_div_iff₀ (by positivity)] at a
  have e : S ^ 2 * (φ₁ * d₁) = φ₂ * d₂ := by rw [hS2]; field_simp
  have b : d₂ < S * (τ - d₂) := by linarith
  have hτd : d₂ < τ := by
    by_contra hc
    push Not at hc
    have : S * (τ - d₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le (by linarith)
    linarith
  refine ⟨hτd, ?_⟩
  have c : d₂ ^ 2 < (S * (τ - d₂)) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 b) (by positivity : 0 < S * (τ - d₂) + d₂)]
  have f : φ₁ * d₁ * d₂ ^ 2 < φ₂ * d₂ * (τ - d₂) ^ 2 := by
    calc φ₁ * d₁ * d₂ ^ 2 < φ₁ * d₁ * (S * (τ - d₂)) ^ 2 :=
          mul_lt_mul_of_pos_left c (by positivity)
      _ = S ^ 2 * (φ₁ * d₁) * (τ - d₂) ^ 2 := by ring
      _ = φ₂ * d₂ * (τ - d₂) ^ 2 := by rw [e]
  have f' : (φ₁ * d₁ * d₂) * d₂ < (φ₂ * (τ - d₂) ^ 2) * d₂ := by nlinarith
  exact lt_of_mul_lt_mul_right f' h4.le

/-- A convex quadratic that is not positive at two points is not positive between them. -/
lemma quad_le {A B C a b y : ℝ} (hA : 0 ≤ A) (hay : a ≤ y) (hyb : y ≤ b)
    (ha : A * a ^ 2 + B * a + C ≤ 0) (hb : A * b ^ 2 + B * b + C ≤ 0) :
    A * y ^ 2 + B * y + C ≤ 0 := by
  rcases (hay.trans hyb).lt_or_eq with hab | hab
  · have key : (b - a) * (A * y ^ 2 + B * y + C) = (b - y) * (A * a ^ 2 + B * a + C)
        + (y - a) * (A * b ^ 2 + B * b + C) - A * ((b - a) * (y - a) * (b - y)) := by ring
    have t1 : (b - y) * (A * a ^ 2 + B * a + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
    have t2 : (y - a) * (A * b ^ 2 + B * b + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hb
    have t3 : 0 ≤ A * ((b - a) * (y - a) * (b - y)) := by
      apply mul_nonneg hA
      apply mul_nonneg (mul_nonneg _ _) _ <;> linarith
    have t4 : (b - a) * (A * y ^ 2 + B * y + C) ≤ 0 := by rw [key]; linarith
    by_contra hc
    push Not at hc
    have := mul_pos (sub_pos.2 hab) hc
    linarith
  · have : y = a := le_antisymm (hab ▸ hyb) hay
    rw [this]; exact ha

/-- `φ₁ (τ - d)² - φ₂ d (C - d)` is convex in `d`.  With `d₁ = d` and `d₂ = C - d` it is positive
(and `d < τ`) exactly on the third line of Eq. 19. -/
lemma G_le {φ₁ φ₂ τ C a b d : ℝ} (h1 : 0 < φ₁) (h2 : 0 < φ₂) (had : a ≤ d) (hdb : d ≤ b)
    (ha : φ₁ * (τ - a) ^ 2 ≤ φ₂ * a * (C - a)) (hb : φ₁ * (τ - b) ^ 2 ≤ φ₂ * b * (C - b)) :
    φ₁ * (τ - d) ^ 2 ≤ φ₂ * d * (C - d) := by
  have e : ∀ z, φ₁ * (τ - z) ^ 2 - φ₂ * z * (C - z)
      = (φ₁ + φ₂) * z ^ 2 + (-(2 * φ₁ * τ + φ₂ * C)) * z + φ₁ * τ ^ 2 := fun z => by ring
  have := quad_le (A := φ₁ + φ₂) (B := -(2 * φ₁ * τ + φ₂ * C)) (C := φ₁ * τ ^ 2)
    (by linarith) had hdb (by rw [← e]; linarith) (by rw [← e]; linarith)
  rw [← e] at this
  linarith

/-- The same function at `d_B = C (w + 1) / (2 w)`, where `w = √(1 + φ₂ / φ₁)`. -/
lemma G_dB {φ₁ φ₂ τ C w : ℝ} (h1 : 0 < φ₁) (hw : 1 < w)
    (hw2 : φ₁ * w ^ 2 = φ₁ + φ₂) :
    φ₁ * (τ - C * (w + 1) / (2 * w)) ^ 2
        - φ₂ * (C * (w + 1) / (2 * w)) * (C - C * (w + 1) / (2 * w))
      = φ₁ * (τ - C * (1 + w) / 2) * (τ - C * (w + 1) * (2 - w) / (2 * w)) := by
  have hφ : φ₂ = φ₁ * (w ^ 2 - 1) := by linarith
  have hw0 : w ≠ 0 := by positivity
  rw [hφ]
  field_simp
  ring

/-- With `τ = C (1 + w) / 2` it is a square: `g ≤ M` in the proof. -/
lemma G_M {φ₁ φ₂ C w d : ℝ} (hw : 1 < w) (hw2 : φ₁ * w ^ 2 = φ₁ + φ₂) :
    φ₁ * (C * (1 + w) / 2 - d) ^ 2 - φ₂ * d * (C - d)
      = (φ₁ + φ₂) * (d - C * (w + 1) / (2 * w)) ^ 2 := by
  have hφ : φ₂ = φ₁ * (w ^ 2 - 1) := by linarith
  have hw0 : w ≠ 0 := by positivity
  rw [hφ]
  field_simp
  ring

lemma dB_factor_pos {C w τ : ℝ} (hC : 0 < C) (hw : 1 < w) (hτ : C < τ) :
    0 < τ - C * (w + 1) * (2 - w) / (2 * w) := by
  have : C * (w + 1) * (2 - w) / (2 * w) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hC (mul_pos (by linarith : (0 : ℝ) < w + 2) (by linarith : (0 : ℝ) < w - 1))]
  linarith

end tools

/-! ### Stage 2 of Theorems 2, 3 and 4 -/

section stage2
variable {φ₁ φ₂ d₁ d₂ τ t : ℝ}

/-- **Theorem 2, stage 2.** If the TO is weaker than both agencies, it attacks the more attractive
game only, and at a tie any split is best. -/
theorem theorem2_split (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (a1 : τ < d₁) (a2 : τ < d₂) :
    (φ₁ / d₁ < φ₂ / d₂ → (IsBest φ₁ φ₂ d₁ d₂ τ t ↔ t = 0)) ∧
    (φ₁ / d₁ = φ₂ / d₂ → (IsBest φ₁ φ₂ d₁ d₂ τ t ↔ 0 ≤ t ∧ t ≤ τ)) ∧
    (φ₂ / d₂ < φ₁ / d₁ → (IsBest φ₁ φ₂ d₁ d₂ τ t ↔ t = τ)) := by
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · rw [stage2 h1 h2 h3 h4 hτ hh]
    have := d₂_le_δ h1 h2 h3 h4 hh.le
    unfold best₁
    rw [ite_eq_left (by linarith)]
  · rw [stage2_tie_weak h1 h2 h3 h4 hτ hh (by linarith)]
    exact ⟨fun ⟨a, b, _, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, by linarith, by linarith⟩⟩
  · rw [isBest_swap_iff, stage2 h2 h1 h4 h3 hτ hh]
    have := d₂_le_δ h2 h1 h4 h3 hh.le
    unfold best₁
    rw [ite_eq_left (by linarith)]
    constructor <;> intro h <;> linarith

/-- **Theorem 3, stage 2.** If the TO's best split of Eq. 19 gives both games more than the
agency's budget, it is the only best split. -/
theorem theorem3_split (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hs : d₁ + d₂ < τ) (a1 : d₁ < τ / (1 + σ φ₁ φ₂ d₁ d₂))
    (a2 : d₂ < σ φ₁ φ₂ d₁ d₂ * τ / (1 + σ φ₁ φ₂ d₁ d₂)) :
    IsBest φ₁ φ₂ d₁ d₂ τ t ↔ t = τ / (1 + σ φ₁ φ₂ d₁ d₂) := by
  have hS := σ_pos h1 h2 h3 h4
  have hD := δ_eq h1 h2 h3 h4
  have a1' := a1
  rw [lt_div_iff₀ (by positivity)] at a1'
  -- the third line of Eq. 19: `τ > δ + d₁`
  have l1 : ¬ τ ≤ δ φ₁ φ₂ d₁ d₂ := by rw [hD]; nlinarith
  have l2 : ¬ τ ≤ δ φ₁ φ₂ d₁ d₂ + d₁ := by rw [hD]; nlinarith
  have hb : best₁ φ₁ φ₂ d₁ d₂ τ = τ / (1 + σ φ₁ φ₂ d₁ d₂) := by
    unfold best₁; rw [ite_eq_right l1, ite_eq_right l2]
  rcases lt_trichotomy (φ₁ / d₁) (φ₂ / d₂) with hh | hh | hh
  · rw [stage2 h1 h2 h3 h4 hτ hh, hb]
  · rw [stage2_tie_strong h1 h2 h3 h4 hτ hh hs.le, hb]
  · -- game 1 is the more attractive one: the same with the games exchanged
    have hS' := σ_pos h2 h1 h4 h3
    have hm := σ_mul_swap h1 h2 h3 h4
    have hD' := δ_eq h2 h1 h4 h3
    have a2' := a2
    rw [lt_div_iff₀ (by positivity)] at a2'
    have k : δ φ₂ φ₁ d₂ d₁ * σ φ₁ φ₂ d₁ d₂ = d₂ := by
      rw [hD', mul_assoc, mul_comm d₂, ← mul_assoc, mul_comm (σ φ₂ φ₁ d₂ d₁), hm, one_mul]
    have l1' : ¬ τ ≤ δ φ₂ φ₁ d₂ d₁ := by
      intro h
      have : δ φ₂ φ₁ d₂ d₁ * σ φ₁ φ₂ d₁ d₂ ≥ τ * σ φ₁ φ₂ d₁ d₂ := by nlinarith
      nlinarith
    have l2' : ¬ τ ≤ δ φ₂ φ₁ d₂ d₁ + d₂ := by
      intro h
      have : (δ φ₂ φ₁ d₂ d₁ + d₂) * σ φ₁ φ₂ d₁ d₂ ≥ τ * σ φ₁ φ₂ d₁ d₂ := by nlinarith
      nlinarith
    rw [isBest_swap_iff, stage2 h2 h1 h4 h3 hτ hh]
    unfold best₁
    rw [ite_eq_right l1', ite_eq_right l2']
    have e : σ φ₂ φ₁ d₂ d₁ = 1 / σ φ₁ φ₂ d₁ d₂ := by
      rw [eq_div_iff hS.ne']; linarith
    rw [e]
    have hS0 : σ φ₁ φ₂ d₁ d₂ ≠ 0 := hS.ne'
    have h1S : 1 + σ φ₁ φ₂ d₁ d₂ ≠ 0 := by positivity
    constructor
    · intro h
      have : t = τ - τ / (1 + 1 / σ φ₁ φ₂ d₁ d₂) := by linarith
      rw [this]; field_simp; ring
    · intro h
      rw [h]; field_simp; ring

/-- **Theorem 4, stage 2.** On the middle line of Eq. 19 the TO gives `δ` to game 2. -/
theorem theorem4_split (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (a1 : δ φ₁ φ₂ d₁ d₂ < τ) (a2 : τ < δ φ₁ φ₂ d₁ d₂ + d₁) (a3 : d₂ < δ φ₁ φ₂ d₁ d₂) :
    IsBest φ₁ φ₂ d₁ d₂ τ t ↔ t = τ - δ φ₁ φ₂ d₁ d₂ := by
  rw [stage2 h1 h2 h3 h4 hτ (hot_of_δ h1 h2 h3 h4 a3)]
  unfold best₁
  rw [ite_eq_right (not_le.mpr a1), ite_eq_left a2.le]

end stage2

/-! ### Stage 1: more tools -/

section tools1
variable {φ₁ φ₂ c₁ c₂ τ r : ℝ}

/-- `w = √(1 + φ₂ / φ₁)` and what is known about it. -/
lemma w_facts (h1 : 0 < φ₁) (h2 : 0 < φ₂) :
    1 < √((φ₁ + φ₂) / φ₁) ∧ φ₁ * √((φ₁ + φ₂) / φ₁) ^ 2 = φ₁ + φ₂ ∧
      √(φ₁ / (φ₁ + φ₂)) = 1 / √((φ₁ + φ₂) / φ₁) ∧ √(φ₂ / φ₁) < √((φ₁ + φ₂) / φ₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ h1]; linarith
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · rw [show φ₁ / (φ₁ + φ₂) = ((φ₁ + φ₂) / φ₁)⁻¹ from (inv_div _ _).symm, Real.sqrt_inv, one_div]
  · exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) h1)

/-- A transfer in `[0, rbar)` exists only if game 2 is the more attractive one at the start. -/
lemma hκ_of (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (h0 : 0 ≤ r)
    (hr : r < rbar φ₁ φ₂ c₁ c₂) : φ₁ / c₁ < φ₂ / c₂ := by
  have := (hot_iff (c₁ := c₁) (c₂ := c₂) (r := 0) h1 h2 (by linarith) (by linarith)).mpr
    (by linarith)
  simpa using this

/-- The transfer `r_B` of case (i), written with `w`. -/
lemma rB_eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) :
    (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂))
      = ((c₁ - c₂) * √((φ₁ + φ₂) / φ₁) - (c₁ + c₂)) / (2 * √((φ₁ + φ₂) / φ₁)) := by
  obtain ⟨hw1, -, e2, -⟩ := w_facts h1 h2
  rw [e2]
  have : √((φ₁ + φ₂) / φ₁) ≠ 0 := by positivity
  field_simp

/-- `r_B > 0` without square roots. -/
lemma rB_pos_iff (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hc : c₂ ≤ c₁) :
    0 < (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂)) ↔
      4 * c₁ * c₂ * φ₁ < (c₁ - c₂) ^ 2 * φ₂ := by
  obtain ⟨hw1, hw2, -, -⟩ := w_facts h1 h2
  rw [rB_eq h1 h2]
  generalize √((φ₁ + φ₂) / φ₁) = w at hw1 hw2 ⊢
  have hw0 : 0 < w := by linarith
  rw [div_pos_iff_of_pos_right (by positivity), sub_pos]
  constructor
  · intro h
    have hd : 0 < c₁ - c₂ := by
      by_contra hc'
      push Not at hc'
      nlinarith
    have a : (c₁ + c₂) ^ 2 < ((c₁ - c₂) * w) ^ 2 := by
      nlinarith [mul_pos hd hw0]
    have b : (c₁ + c₂) ^ 2 * φ₁ < (c₁ - c₂) ^ 2 * (φ₁ * w ^ 2) := by
      nlinarith [mul_lt_mul_of_pos_right a h1]
    rw [hw2] at b
    nlinarith
  · intro h
    by_contra hc'
    push Not at hc'
    have hd : 0 ≤ (c₁ - c₂) * w := mul_nonneg (by linarith) hw0.le
    have a : ((c₁ - c₂) * w) ^ 2 ≤ (c₁ + c₂) ^ 2 := by nlinarith
    have b : (c₁ - c₂) ^ 2 * (φ₁ * w ^ 2) ≤ (c₁ + c₂) ^ 2 * φ₁ := by
      nlinarith [mul_le_mul_of_nonneg_right a h1.le]
    rw [hw2] at b
    nlinarith

/-- If `r_B ≤ 0`, the donor's budget share is at most `y_B`. -/
lemma hB_of (h1 : 0 < φ₁) (h2 : 0 < φ₂)
    (h : (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂)) ≤ 0) :
    (c₁ - c₂) * √((φ₁ + φ₂) / φ₁) ≤ c₁ + c₂ := by
  obtain ⟨hw1, -, -, -⟩ := w_facts h1 h2
  rw [rB_eq h1 h2] at h
  have := (div_nonpos_iff.mp h)
  rcases this with ⟨_, b⟩ | ⟨a, _⟩
  · have : (0 : ℝ) < 2 * √((φ₁ + φ₂) / φ₁) := by positivity
    linarith
  · linarith

/-- The condition of Theorem 3 without square roots. -/
lemma cond3_iff (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) :
    √(φ₁ / φ₂) < (c₁ - c₂) / (2 * √(c₁ * c₂)) ↔ 4 * c₁ * c₂ * φ₁ < (c₁ - c₂) ^ 2 * φ₂ ∧
      c₂ < c₁ := by
  have hp : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (by positivity)
  have hp2 : √(c₁ * c₂) ^ 2 = c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hq : 0 ≤ √(φ₁ / φ₂) := Real.sqrt_nonneg _
  have hq2 : √(φ₁ / φ₂) ^ 2 * φ₂ = φ₁ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  generalize √(c₁ * c₂) = p at hp hp2 ⊢
  generalize √(φ₁ / φ₂) = q at hq hq2 ⊢
  rw [lt_div_iff₀ (by positivity)]
  have e : (q * (2 * p)) ^ 2 * φ₂ = 4 * c₁ * c₂ * φ₁ := by
    calc (q * (2 * p)) ^ 2 * φ₂ = 4 * p ^ 2 * (q ^ 2 * φ₂) := by ring
      _ = 4 * c₁ * c₂ * φ₁ := by rw [hp2, hq2]; ring
  have h0 : 0 ≤ q * (2 * p) := by positivity
  constructor
  · intro h
    have a : (q * (2 * p)) ^ 2 < (c₁ - c₂) ^ 2 := by nlinarith
    exact ⟨by nlinarith [mul_lt_mul_of_pos_right a h2], by linarith⟩
  · rintro ⟨h, hc⟩
    have a : (q * (2 * p)) ^ 2 < (c₁ - c₂) ^ 2 := by
      have : (q * (2 * p)) ^ 2 * φ₂ < (c₁ - c₂) ^ 2 * φ₂ := by linarith
      exact lt_of_mul_lt_mul_right this h2.le
    by_contra hc'
    push Not at hc'
    nlinarith [mul_le_mul hc' hc' (by linarith) h0]

/-- The condition of Theorem 4 without square roots. -/
lemma cond4_iff (_h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ) :
    √(φ₁ * c₂ / (φ₂ * c₁)) < (c₁ + c₂) / (2 * τ) ↔
      4 * φ₁ * τ ^ 2 * c₂ < φ₂ * (c₁ + c₂) ^ 2 * c₁ := by
  rw [Real.sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

end tools1

/-! ### Stage 1: the algebra of the cases without a transfer -/

section arith
variable {φ₁ φ₂ c₁ c₂ τ w ξ d D r : ℝ}

/-- Below `M`, the third line of Eq. 19 fails at `d_B` (for `τ > C`). -/
lemma gB_le (h1 : 0 < φ₁) (hC : 0 < c₁ + c₂) (hw1 : 1 < w) (hw2 : φ₁ * w ^ 2 = φ₁ + φ₂)
    (hs : c₁ + c₂ < τ) (hM : τ < (c₁ + c₂) / 2 * (1 + w)) :
    φ₁ * (τ - (c₁ + c₂) * (w + 1) / (2 * w)) ^ 2 ≤
      φ₂ * ((c₁ + c₂) * (w + 1) / (2 * w)) * ((c₁ + c₂) - (c₁ + c₂) * (w + 1) / (2 * w)) := by
  have e := G_dB (φ₂ := φ₂) (τ := τ) (C := c₁ + c₂) h1 hw1 hw2
  have k := mul_pos h1 (mul_pos (by linarith : 0 < (c₁ + c₂) * (1 + w) / 2 - τ)
    (dB_factor_pos hC hw1 hs))
  linarith

/-- The third line holds at every `d ≤ c₁` if it holds at `c₁ ≤ d_B` and fails at `d_B`. -/
lemma third_below (h1 : 0 < φ₁) (h2 : 0 < φ₂) {dB : ℝ} (hcB : c₁ ≤ dB)
    (gB : φ₁ * (τ - dB) ^ 2 ≤ φ₂ * dB * ((c₁ + c₂) - dB))
    (h3 : φ₂ * c₁ * c₂ < φ₁ * (τ - c₁) ^ 2) (hd : d ≤ c₁) :
    φ₂ * d * ((c₁ + c₂) - d) < φ₁ * (τ - d) ^ 2 := by
  by_contra hc
  push Not at hc
  have := G_le (C := c₁ + c₂) h1 h2 hd hcB hc gB
  rw [show c₁ + c₂ - c₁ = c₂ by ring] at this
  linarith

/-- ... so no transfer up to `rbar < c₁` protects the donor. -/
lemma unsafe_below (h1 : 0 < φ₁) (h2 : 0 < φ₂) {dB : ℝ} (hcB : c₁ ≤ dB)
    (gB : φ₁ * (τ - dB) ^ 2 ≤ φ₂ * dB * ((c₁ + c₂) - dB))
    (h3 : φ₂ * c₁ * c₂ < φ₁ * (τ - c₁) ^ 2) (hc1τ : c₁ < τ) (h0 : 0 ≤ r) (hd : 0 < c₁ - r) :
    φ₂ * (c₁ - r) * (c₂ + r) < φ₁ * τ ^ 2 := by
  have a := third_below (d := c₁ - r) h1 h2 hcB gB h3 (by linarith)
  rw [show c₁ + c₂ - (c₁ - r) = c₂ + r by ring] at a
  have b : (τ - (c₁ - r)) ^ 2 < τ ^ 2 := by
    have := mul_pos hd (by linarith : 0 < 2 * τ - (c₁ - r))
    nlinarith
  linarith [mul_lt_mul_of_pos_left b h1]

/-- In case (ii), `G(d_C) ≤ 0` at `d_C = C / (1 + ξ)` (for `τ > C`). -/
lemma gC_le (h1 : 0 < φ₁) (hτ : 0 < τ) (hξ0 : 0 < ξ)
    (hw2 : φ₁ * w ^ 2 = φ₁ + φ₂) (hξ : φ₂ * (c₁ + c₂) ^ 2 = 4 * φ₁ * τ ^ 2 * ξ)
    (hC : 0 < c₁ + c₂) (hs : c₁ + c₂ < τ) (hM : τ < (c₁ + c₂) / 2 * (1 + w)) :
    φ₁ * (τ - (c₁ + c₂) / (1 + ξ)) ^ 2 ≤
      φ₂ * ((c₁ + c₂) / (1 + ξ)) * ((c₁ + c₂) - (c₁ + c₂) / (1 + ξ)) := by
  have q2 : (2 * τ - (c₁ + c₂)) ^ 2 < ((c₁ + c₂) * w) ^ 2 := by
    have q0 : 0 < 2 * τ - (c₁ + c₂) := by linarith
    have q1 : 2 * τ - (c₁ + c₂) < (c₁ + c₂) * w := by linarith
    exact pow_lt_pow_left₀ q1 q0.le two_ne_zero
  have q3 : φ₁ * (2 * τ - (c₁ + c₂)) ^ 2 < (c₁ + c₂) ^ 2 * (φ₁ + φ₂) := by
    have := mul_lt_mul_of_pos_left q2 h1
    have e : φ₁ * ((c₁ + c₂) * w) ^ 2 = (c₁ + c₂) ^ 2 * (φ₁ + φ₂) := by rw [← hw2]; ring
    linarith
  have q4 : τ - τ * ξ - (c₁ + c₂) < 0 := by
    have : 4 * φ₁ * τ * (τ - τ * ξ - (c₁ + c₂)) < 0 := by linarith
    by_contra hq
    push Not at hq
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * φ₁ * τ) hq
    linarith
  have q5 : 0 < τ + 3 * τ * ξ - (c₁ + c₂) := by linarith [mul_pos hτ hξ0]
  have e1 : φ₁ * (τ - (c₁ + c₂) / (1 + ξ)) ^ 2 -
      φ₂ * ((c₁ + c₂) / (1 + ξ)) * ((c₁ + c₂) - (c₁ + c₂) / (1 + ξ))
      = (φ₁ * (τ * (1 + ξ) - (c₁ + c₂)) ^ 2 - φ₂ * (c₁ + c₂) ^ 2 * ξ) / (1 + ξ) ^ 2 := by
    have : (1 + ξ) ≠ 0 := by positivity
    field_simp
    ring
  have e2 : φ₁ * (τ * (1 + ξ) - (c₁ + c₂)) ^ 2 - φ₂ * (c₁ + c₂) ^ 2 * ξ
      = φ₁ * ((τ - τ * ξ - (c₁ + c₂)) * (τ + 3 * τ * ξ - (c₁ + c₂))) := by
    rw [hξ]; ring
  have k : φ₁ * ((τ - τ * ξ - (c₁ + c₂)) * (τ + 3 * τ * ξ - (c₁ + c₂))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1.le (mul_nonpos_iff.mpr (Or.inr ⟨q4.le, q5.le⟩))
  have : (φ₁ * (τ * (1 + ξ) - (c₁ + c₂)) ^ 2 - φ₂ * (c₁ + c₂) ^ 2 * ξ) / (1 + ξ) ^ 2 ≤ 0 := by
    rw [e2]
    exact div_nonpos_of_nonpos_of_nonneg k (by positivity)
  linarith

/-- In case (ii) the formula of Theorem 5 gives no transfer, as `d_C ≤ c₁`. -/
lemma ii_nonpos (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ) (hC : 0 < c₁ + c₂) (hw1 : 1 < w)
    (hw2 : φ₁ * w ^ 2 = φ₁ + φ₂) (hs : c₁ + c₂ < τ) (hM : τ < (c₁ + c₂) / 2 * (1 + w))
    (hcB : c₁ ≤ (c₁ + c₂) * (w + 1) / (2 * w)) (h3 : φ₂ * c₁ * c₂ < φ₁ * (τ - c₁) ^ 2) :
    (φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
      (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2)) ≤ 0 := by
  generalize hξd : φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) = ξ
  have hξ0 : 0 < ξ := by rw [← hξd]; positivity
  have hξ : φ₂ * (c₁ + c₂) ^ 2 = 4 * φ₁ * τ ^ 2 * ξ := by rw [← hξd]; field_simp
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  by_contra hc
  push Not at hc
  have hdC : (c₁ + c₂) / (1 + ξ) ≤ c₁ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have gC := gC_le h1 hτ hξ0 hw2 hξ hC hs hM
  have gB := gB_le (φ₂ := φ₂) h1 hC hw1 hw2 hs hM
  have := G_le (C := c₁ + c₂) h1 h2 hdC hcB gC gB
  rw [show c₁ + c₂ - c₁ = c₂ by ring] at this
  linarith

/-- On the middle line with `ξ c₁ ≤ c₂`, no transfer up to `rbar` protects the donor. -/
lemma mid_unsafe (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc2 : 0 < c₂) (hD : 0 < D)
    (hD2 : φ₁ * D ^ 2 = φ₂ * c₁ * c₂) (a1 : D < τ)
    (hξ : φ₂ * (c₁ + c₂) ^ 2 * c₁ ≤ 4 * φ₁ * τ ^ 2 * c₂) (h0 : 0 ≤ r) (hd : 0 < c₁ - r) :
    φ₂ * (c₁ - r) * (c₂ + r) < φ₁ * τ ^ 2 := by
  have hC : 0 < c₁ + c₂ := by linarith
  rcases lt_or_ge (φ₂ * (c₁ + c₂) ^ 2) (4 * φ₁ * τ ^ 2) with hbig | hsmall
  · -- `τ > √γ C / 2`: the TO beats every split of the budgets
    have a : 4 * ((c₁ - r) * (c₂ + r)) ≤ (c₁ + c₂) ^ 2 := by
      have := sq_nonneg (c₁ - r - (c₂ + r))
      nlinarith
    linarith [mul_le_mul_of_nonneg_left a h2.le]
  · -- otherwise `ξ ≥ 1`, so `c₁ ≤ c₂`, and the attack is largest at `r = 0`
    have hcc : c₁ ≤ c₂ := by
      have b := mul_le_mul_of_nonneg_right hsmall hc2.le
      have : φ₂ * (c₁ + c₂) ^ 2 * c₁ ≤ φ₂ * (c₁ + c₂) ^ 2 * c₂ := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have a : (c₁ - r) * (c₂ + r) ≤ c₁ * c₂ := by
      have := mul_nonneg h0 (by linarith : 0 ≤ c₂ - c₁ + r)
      nlinarith
    have b : D ^ 2 < τ ^ 2 := pow_lt_pow_left₀ a1 hD.le two_ne_zero
    linarith [mul_le_mul_of_nonneg_left a h2.le, mul_lt_mul_of_pos_left b h1]

/-- On the middle line `τ < D + c₁ ≤ M C`, so case (i) does not occur. -/
lemma mid_not_i (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hw1 : 1 < w)
    (hw2 : φ₁ * w ^ 2 = φ₁ + φ₂) (hD2 : φ₁ * D ^ 2 = φ₂ * c₁ * c₂)
    (a2 : τ < D + c₁) : ¬ (c₁ + c₂) / 2 * (1 + w) ≤ τ := by
  intro hi
  have g := G_M (φ₂ := φ₂) (C := c₁ + c₂) (d := c₁) hw1 hw2
  have g0 : 0 ≤ (φ₁ + φ₂) * (c₁ - (c₁ + c₂) * (w + 1) / (2 * w)) ^ 2 := by positivity
  rw [show c₁ + c₂ - c₁ = c₂ by ring] at g
  have hM : c₁ < (c₁ + c₂) * (1 + w) / 2 := by nlinarith
  have a : ((c₁ + c₂) * (1 + w) / 2 - c₁) ^ 2 ≤ (τ - c₁) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b : φ₂ * c₁ * c₂ ≤ φ₁ * (τ - c₁) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left a h1.le]
  have c : (τ - c₁) ^ 2 < D ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  linarith [mul_lt_mul_of_pos_left c h1]

/-- On the middle line with `ξ c₁ ≤ c₂`, case (iii) does not occur. -/
lemma mid_not_iii (h1 : 0 < φ₁) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ' : φ₁ * c₂ < φ₂ * c₁) (hξ : φ₂ * (c₁ + c₂) ^ 2 * c₁ ≤ 4 * φ₁ * τ ^ 2 * c₂) :
    ¬ (φ₂ ≤ φ₁ ∧ φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ ∧ τ ≤ (c₁ + c₂) / 2) := by
  rintro ⟨_, _, h⟩
  have a : 4 * τ ^ 2 ≤ (c₁ + c₂) ^ 2 := by nlinarith
  have b := mul_le_mul_of_nonneg_left a (mul_pos h1 hc2).le
  have c := mul_pos (by positivity : (0 : ℝ) < (c₁ + c₂) ^ 2) (sub_pos.2 hκ')
  linarith

end arith

/-! ### Stage 1: when no transfer is made -/

section none
variable {φ₁ φ₂ c₁ c₂ τ : ℝ} {T : ℝ → ℝ → ℝ} {x y : ℝ}

/-- **No transfer, strong TO** (Step 6, Theorem 3 with `r* = 0`).  Game 2 is the more attractive
one, the TO is stronger than both agencies together, it attacks the donor on the third line of
Eq. 19 when nothing is given (`τ > c₁ + δ`), and `r_B ≤ 0` (the donor's share is at most `y_B`).
Then the only equilibrium is no transfer. -/
lemma none_strong (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hs : c₁ + c₂ < τ) (h3 : φ₂ * c₁ * c₂ < φ₁ * (τ - c₁) ^ 2)
    (hB : (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂)) ≤ 0) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = 0 ∧ y = 0 := by
  have hC : 0 < c₁ + c₂ := by positivity
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have hB' := hB_of h1 h2 hB
  obtain ⟨hw1, hw2, -, hγw⟩ := w_facts h1 h2
  suffices key : Transfer φ₁ φ₂ c₁ c₂ τ T x ↔ x = 0 by
    rw [theorem5 h1 h2 hc1 hc2 hτ hκ hT, key, and_comm]
  unfold Transfer
  generalize √((φ₁ + φ₂) / φ₁) = w at hw1 hw2 hγw hB' ⊢
  have hw0 : 0 < w := by linarith
  have hcB : c₁ ≤ (c₁ + c₂) * (w + 1) / (2 * w) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have unsafe_all : τ < (c₁ + c₂) / 2 * (1 + w) →
      ∀ r, 0 ≤ r → r ≤ rbar φ₁ φ₂ c₁ c₂ → φ₂ * (c₁ - r) * (c₂ + r) < φ₁ * τ ^ 2 :=
    fun hM r h0 hr => unsafe_below h1 h2 hcB (gB_le h1 hC hw1 hw2 hs hM) h3 (by linarith) h0
      (by linarith)
  have iv_M : τ ≤ (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) → τ < (c₁ + c₂) / 2 * (1 + w) := by
    intro h
    have : max 1 √(φ₂ / φ₁) < 1 + w := max_lt (by linarith) (by linarith)
    have := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < (c₁ + c₂) / 2)
    linarith
  constructor
  · rintro (⟨_, hx⟩ | ⟨⟨_, hhi⟩, hx⟩ | ⟨⟨_, _, hiii⟩, _⟩ | ⟨⟨hiv, _⟩, hx⟩)
    · rw [hx]; exact max_eq_left hB
    · rw [hx]; exact max_eq_left (ii_nonpos h1 h2 hτ hC hw1 hw2 hs hhi hcB h3)
    · linarith
    · have hM := iv_M hiv
      rcases hx with ⟨h0, hxR, hsafe⟩ | ⟨hxR, hsafe, _⟩ | ⟨hx0, _⟩
      · exact absurd hsafe (not_le.mpr (unsafe_all hM x h0 hxR.le))
      · exact absurd hsafe (not_le.mpr (unsafe_all hM x (by rw [hxR]; exact hR0.le) hxR.le))
      · exact hx0
  · rintro rfl
    rcases le_or_gt ((c₁ + c₂) / 2 * (1 + w)) τ with ha | ha
    · exact Or.inl ⟨ha, (max_eq_left hB).symm⟩
    rcases lt_or_ge ((c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁)) τ with hb | hb
    · exact Or.inr (Or.inl ⟨⟨hb, ha⟩,
        (max_eq_left (ii_nonpos h1 h2 hτ hC hw1 hw2 hs ha hcB h3)).symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨⟨hb, fun h => by linarith [h.2.2]⟩,
        Or.inr (Or.inr ⟨rfl, fun r h0 hr => unsafe_all ha r h0 hr.le⟩)⟩))

/-- **No transfer, middle line** (Step 6, Theorem 4 with `r* = 0`).  Game 2 is the more attractive
one, the TO attacks the donor on the middle line of Eq. 19 when nothing is given
(`δ < τ < δ + c₁`), and `ξ c₁ ≤ c₂`.  Then the only equilibrium is no transfer. -/
lemma none_mid (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (a1 : δ φ₁ φ₂ c₁ c₂ < τ) (a2 : τ < δ φ₁ φ₂ c₁ c₂ + c₁)
    (hr : (φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
        (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2)) ≤ 0) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = 0 ∧ y = 0 := by
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have hD := δ_pos h1 h2 hc1 hc2
  have hD2 := δ_sq h1 h2 hc1 hc2
  obtain ⟨hw1, hw2, -, -⟩ := w_facts h1 h2
  have hκ' : φ₁ * c₂ < φ₂ * c₁ := by rwa [div_lt_div_iff₀ hc1 hc2] at hκ
  -- `ξ c₁ ≤ c₂`, without division
  have hξ : φ₂ * (c₁ + c₂) ^ 2 * c₁ ≤ 4 * φ₁ * τ ^ 2 * c₂ := by
    have hden : 0 < 1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) := by positivity
    have hnum : φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂ ≤ 0 := by
      by_contra hc
      push Not at hc
      exact absurd hr (not_le.mpr (div_pos hc hden))
    rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ (by positivity)] at hnum
    linarith
  have unsafe_all : ∀ r, 0 ≤ r → r ≤ rbar φ₁ φ₂ c₁ c₂ →
      φ₂ * (c₁ - r) * (c₂ + r) < φ₁ * τ ^ 2 :=
    fun r h0 hr => mid_unsafe h1 h2 hc2 hD hD2 a1 hξ h0 (by linarith)
  have not_i := mid_not_i h1 h2 hc1 hc2 hw1 hw2 hD2 a2
  have not_iii := mid_not_iii h1 hc1 hc2 hτ hκ' hξ
  suffices key : Transfer φ₁ φ₂ c₁ c₂ τ T x ↔ x = 0 by
    rw [theorem5 h1 h2 hc1 hc2 hτ hκ hT, key, and_comm]
  unfold Transfer
  constructor
  · rintro (⟨hi, _⟩ | ⟨_, hx⟩ | ⟨hiii, _⟩ | ⟨_, hx⟩)
    · exact absurd hi not_i
    · rw [hx]; exact max_eq_left hr
    · exact absurd hiii not_iii
    · rcases hx with ⟨h0, hxR, hsafe⟩ | ⟨hxR, hsafe, _⟩ | ⟨hx0, _⟩
      · exact absurd hsafe (not_le.mpr (unsafe_all x h0 hxR.le))
      · exact absurd hsafe (not_le.mpr (unsafe_all x (by rw [hxR]; exact hR0.le) hxR.le))
      · exact hx0
  · rintro rfl
    rcases le_or_gt ((c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁))) τ with ha | ha
    · exact absurd ha not_i
    rcases lt_or_ge ((c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁)) τ with hb | hb
    · exact Or.inr (Or.inl ⟨⟨hb, ha⟩, (max_eq_left hr).symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨⟨hb, not_iii⟩,
        Or.inr (Or.inr ⟨rfl, fun r h0 hr' => unsafe_all r h0 hr'.le⟩)⟩))

end none

/-! ### Theorems 2, 3 and 4 -/

section main
variable {φ₁ φ₂ c₁ c₂ τ r : ℝ} {T : ℝ → ℝ → ℝ} {x y : ℝ}

/-- **Theorem 2**, transfers.  Game 2 is the more attractive one, and the TO is weaker than both
agencies after the transfer `rbar` that makes both games equally attractive.  Then every transfer
`ρ ∈ [0, rbar)` after which the TO is still weaker than both agencies is an equilibrium, with
nothing given back.  (The paper's condition `τ < c₂ + rbar` follows from `τ < c₂ + ρ`.) -/
theorem theorem2 (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (a1 : τ < c₁ - rbar φ₁ φ₂ c₁ c₂)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < rbar φ₁ φ₂ c₁ c₂) (hρτ : τ < c₂ + ρ) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T ρ 0 := by
  have hR1 := rbar_lt h1 h2 hc1 hc2
  refine (theorem5 h1 h2 hc1 hc2 hτ hκ hT).mpr ⟨rfl, ?_⟩
  unfold Transfer
  refine Or.inr (Or.inr (Or.inr ⟨⟨?_, ?_⟩, Or.inl ⟨hρ, hρR, ?_⟩⟩))
  · -- `τ < C / 2`
    have : (c₁ + c₂) / 2 ≤ (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) :=
      le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    linarith
  · -- not case (iii): there `τ ≥ φ₂ C / (φ₁ + φ₂) = c₂ + rbar`
    rintro ⟨_, h, _⟩
    have e : c₂ + rbar φ₁ φ₂ c₁ c₂ = φ₂ * (c₁ + c₂) / (φ₁ + φ₂) := by
      unfold rbar; field_simp; ring
    linarith
  · -- the ESA is safe: `φ₂ d₁ d₂ > φ₁ d₂² > φ₁ τ²`
    have hot := (hot_iff h1 h2 (by linarith) (by linarith)).mpr hρR
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hot
    have a : τ ^ 2 < (c₂ + ρ) ^ 2 := pow_lt_pow_left₀ hρτ hτ.le two_ne_zero
    have b := mul_lt_mul_of_pos_right hot (by linarith : (0 : ℝ) < c₂ + ρ)
    nlinarith [mul_lt_mul_of_pos_left a h1]

/-- **Theorem 2**, transfers, when game 1 is the more attractive one: the same with the agencies
exchanged. -/
theorem theorem2_swap (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₂ / c₂ < φ₁ / c₁) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (a1 : τ < c₂ - rbar φ₂ φ₁ c₂ c₁)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < rbar φ₂ φ₁ c₂ c₁) (hρτ : τ < c₁ + ρ) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T 0 ρ :=
  Equilibrium.swap_iff.mpr (theorem2 h2 h1 hc2 hc1 hτ hκ hT.swap a1 hρ hρR hρτ)

/-- The transfer `r^{*1→2}` of Theorem 3 (for `c₁ ≥ c₂`). -/
noncomputable def transfer3 (φ₁ φ₂ c₁ c₂ : ℝ) : ℝ :=
  if √(φ₁ / φ₂) < (c₁ - c₂) / (2 * √(c₁ * c₂)) then
    (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂))
  else 0

/-- **Theorem 3**, transfers.  Let `c₁ ≥ c₂` and let `r` be the transfer of Theorem 3.  If, after
`r`, the TO is stronger than both agencies together and its best split of Eq. 19 gives each game
more than the agency's budget, then the only equilibrium is: the ESA gives `r`, and the ICT agency
gives nothing. -/
theorem theorem3 (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hc : c₂ ≤ c₁) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hr : r = transfer3 φ₁ φ₂ c₁ c₂)
    (hs : (c₁ - r) + (c₂ + r) < τ)
    (a1 : c₁ - r < τ / (1 + σ φ₁ φ₂ (c₁ - r) (c₂ + r)))
    (a2 : c₂ + r < σ φ₁ φ₂ (c₁ - r) (c₂ + r) * τ / (1 + σ φ₁ φ₂ (c₁ - r) (c₂ + r))) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = r ∧ y = 0 := by
  have hC : 0 < c₁ + c₂ := by positivity
  have hs' : c₁ + c₂ < τ := by linarith
  by_cases P : 4 * c₁ * c₂ * φ₁ < (c₁ - c₂) ^ 2 * φ₂
  · -- a positive transfer `r_B`: case (i) of Theorem 5
    have hcc : c₂ < c₁ := by
      by_contra h
      push Not at h
      rw [le_antisymm h hc, sub_self] at P
      nlinarith [mul_pos (mul_pos hc2 hc2) h1]
    have hrv : r = (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂)) := by
      rw [hr]; unfold transfer3; rw [ite_eq_left ((cond3_iff h1 h2 hc1 hc2).mpr ⟨P, hcc⟩)]
    have hr0 : 0 < r := by rw [hrv]; exact (rB_pos_iff h1 h2 hc1 hc2 hc).mpr P
    have hκ : φ₁ / c₁ < φ₂ / c₂ := by
      rw [div_lt_div_iff₀ hc1 hc2]
      by_contra h
      push Not at h
      have a := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * c₁)
      have b : (c₁ - c₂) ^ 2 < 4 * c₁ ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right b h2]
    obtain ⟨hw1, hw2, e2, -⟩ := w_facts h1 h2
    set w := √((φ₁ + φ₂) / φ₁) with hw
    have hw0 : 0 < w := by linarith
    have hrv1 : r = (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * (1 / w) := by rw [hrv, e2]
    have d1 : c₁ - r = (c₁ + c₂) * (w + 1) / (2 * w) := by
      rw [hrv1]; field_simp; ring
    have d2 : c₂ + r = (c₁ + c₂) - (c₁ + c₂) * (w + 1) / (2 * w) := by
      rw [hrv1]; field_simp; ring
    have p1 : 0 < c₁ - r := by rw [d1]; positivity
    have p2 : 0 < c₂ + r := by
      have : c₂ + r = (c₁ + c₂) * (w - 1) / (2 * w) := by rw [hrv1]; field_simp; ring
      rw [this]
      exact div_pos (mul_pos hC (by linarith)) (by positivity)
    -- the third line holds at `d_B`, so `τ > M C`: case (i)
    have third := (third₁ h1 h2 p1 p2 a1).2
    rw [d1, d2] at third
    have e := G_dB (φ₂ := φ₂) (τ := τ) (C := c₁ + c₂) h1 hw1 hw2
    have f := dB_factor_pos hC hw1 hs'
    have g : 0 < φ₁ * (τ - (c₁ + c₂) * (1 + w) / 2) *
        (τ - (c₁ + c₂) * (w + 1) * (2 - w) / (2 * w)) := by linarith
    have hM : (c₁ + c₂) / 2 * (1 + w) ≤ τ := by
      by_contra hc'
      push Not at hc'
      have k : φ₁ * (τ - (c₁ + c₂) * (1 + w) / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
      have := mul_nonpos_iff.mpr (Or.inr ⟨k, f.le⟩)
      linarith
    rw [case_i h1 h2 hc1 hc2 hτ hκ hT hM, ← hrv, max_eq_right hr0.le, and_comm]
  · -- no transfer
    have hr0 : r = 0 := by
      rw [hr]; unfold transfer3
      rw [ite_eq_right (fun h => P ((cond3_iff h1 h2 hc1 hc2).mp h).1)]
    subst hr0
    simp only [sub_zero, add_zero] at a1 a2
    have hB : (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂)) ≤ 0 :=
      not_lt.mp (fun h => P ((rB_pos_iff h1 h2 hc1 hc2 hc).mp h))
    rcases lt_trichotomy (φ₁ / c₁) (φ₂ / c₂) with hκ | hκ | hκ
    · exact none_strong h1 h2 hc1 hc2 hτ hκ hT hs' (third₁ h1 h2 hc1 hc2 a1).2 hB
    · exact theorem5_tie h1 h2 hc1 hc2 hτ hκ hT
    · -- the ICT agency would be the donor; as `c₂ ≤ c₁` it gives nothing either
      have h3 : φ₁ * c₂ * c₁ < φ₂ * (τ - c₂) ^ 2 := by
        have := (third₂ h1 h2 hc1 hc2 a2).2
        linarith
      have hB' : (c₂ - c₁) / 2 - (c₂ + c₁) / 2 * √(φ₂ / (φ₂ + φ₁)) ≤ 0 := by
        have : 0 ≤ (c₂ + c₁) / 2 * √(φ₂ / (φ₂ + φ₁)) := by positivity
        linarith
      rw [Equilibrium.swap_iff,
        none_strong h2 h1 hc2 hc1 hτ hκ hT.swap (by linarith) h3 hB', and_comm]

/-- **Theorem 3** with the agencies exchanged (`c₂ ≥ c₁`): the ICT agency gives. -/
theorem theorem3_swap (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hc : c₁ ≤ c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hr : r = transfer3 φ₂ φ₁ c₂ c₁)
    (hs : (c₂ - r) + (c₁ + r) < τ)
    (a1 : c₂ - r < τ / (1 + σ φ₂ φ₁ (c₂ - r) (c₁ + r)))
    (a2 : c₁ + r < σ φ₂ φ₁ (c₂ - r) (c₁ + r) * τ / (1 + σ φ₂ φ₁ (c₂ - r) (c₁ + r))) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = 0 ∧ y = r := by
  rw [Equilibrium.swap_iff, theorem3 h2 h1 hc2 hc1 hτ hc hT.swap hr hs a1 a2, and_comm]

/-- The transfer `r^{*1→2}` of Theorem 4. -/
noncomputable def transfer4 (φ₁ φ₂ c₁ c₂ τ : ℝ) : ℝ :=
  if √(φ₁ * c₂ / (φ₂ * c₁)) < (c₁ + c₂) / (2 * τ) then
    (φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
      (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2))
  else 0

/-- **Theorem 4**, transfers.  Let `r` be the transfer of Theorem 4.  If, after `r`, the TO attacks
game 1 on the middle line of Eq. 19 (`δ < τ < δ + d₁`) and the ICT agency is weaker than `δ`, then
the only equilibrium is: the ESA gives `r`, and the ICT agency gives nothing. -/
theorem theorem4 (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hr : r = transfer4 φ₁ φ₂ c₁ c₂ τ)
    (a1 : δ φ₁ φ₂ (c₁ - r) (c₂ + r) < τ) (a2 : τ < δ φ₁ φ₂ (c₁ - r) (c₂ + r) + (c₁ - r))
    (a3 : c₂ + r < δ φ₁ φ₂ (c₁ - r) (c₂ + r)) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = r ∧ y = 0 := by
  have hC : 0 < c₁ + c₂ := by positivity
  by_cases P : 4 * φ₁ * τ ^ 2 * c₂ < φ₂ * (c₁ + c₂) ^ 2 * c₁
  · -- a positive transfer `r_C`: case (ii) of Theorem 5
    have hrv : r = (φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
        (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2)) := by
      rw [hr]; unfold transfer4; rw [ite_eq_left ((cond4_iff h1 h2 hc1 hc2 hτ).mpr P)]
    have hrv' := hrv
    generalize hξd : φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) = ξ at hrv'
    have hξ0 : 0 < ξ := by rw [← hξd]; positivity
    have hξ : φ₂ * (c₁ + c₂) ^ 2 = 4 * φ₁ * τ ^ 2 * ξ := by rw [← hξd]; field_simp
    have hξc : c₂ < ξ * c₁ := by
      have : 4 * φ₁ * τ ^ 2 * c₂ < 4 * φ₁ * τ ^ 2 * (ξ * c₁) := by
        calc 4 * φ₁ * τ ^ 2 * c₂ < φ₂ * (c₁ + c₂) ^ 2 * c₁ := P
          _ = 4 * φ₁ * τ ^ 2 * (ξ * c₁) := by rw [hξ]; ring
      exact lt_of_mul_lt_mul_left this (by positivity)
    have hr0 : 0 < r := by rw [hrv']; exact div_pos (by linarith) (by positivity)
    have d1 : c₁ - r = (c₁ + c₂) / (1 + ξ) := by rw [hrv']; field_simp; ring
    have d2 : c₂ + r = ξ * (c₁ + c₂) / (1 + ξ) := by rw [hrv']; field_simp; ring
    have p1 : 0 < c₁ - r := by rw [d1]; positivity
    have p2 : 0 < c₂ + r := by rw [d2]; positivity
    -- game 2 is the more attractive one after `r`, so the ESA is the donor
    have hκ : φ₁ / c₁ < φ₂ / c₂ :=
      hκ_of h1 h2 hc1 hc2 hr0.le ((hot_iff h1 h2 p1 p2).mp (hot_of_δ h1 h2 p1 p2 a3))
    -- `δ = 2 τ ξ / (1 + ξ)` after the transfer
    have hδ : δ φ₁ φ₂ (c₁ - r) (c₂ + r) = 2 * τ * ξ / (1 + ξ) := by
      have e := δ_sq h1 h2 p1 p2
      have hD := δ_pos h1 h2 p1 p2
      have e' : φ₂ * (c₁ - r) * (c₂ + r) = φ₁ * (2 * τ * ξ / (1 + ξ)) ^ 2 := by
        rw [d1, d2]
        calc φ₂ * ((c₁ + c₂) / (1 + ξ)) * (ξ * (c₁ + c₂) / (1 + ξ))
            = φ₂ * (c₁ + c₂) ^ 2 * ξ / (1 + ξ) ^ 2 := by field_simp
          _ = 4 * φ₁ * τ ^ 2 * ξ * ξ / (1 + ξ) ^ 2 := by rw [hξ]
          _ = φ₁ * (2 * τ * ξ / (1 + ξ)) ^ 2 := by field_simp; ring
      have : δ φ₁ φ₂ (c₁ - r) (c₂ + r) ^ 2 = (2 * τ * ξ / (1 + ξ)) ^ 2 :=
        mul_left_cancel₀ h1.ne' (e.trans e')
      exact (pow_left_inj₀ hD.le (by positivity) two_ne_zero).mp this
    rw [hδ] at a1 a2 a3
    rw [d1] at a2
    rw [d2] at a3
    -- the conditions at the transfer give case (ii)
    have s1 : c₁ + c₂ < 2 * τ := by
      rw [div_lt_div_iff_of_pos_right (by positivity)] at a3
      nlinarith
    have s2 : ξ < 1 := by
      rw [div_lt_iff₀ (by positivity)] at a1
      nlinarith
    have s3 : τ - τ * ξ < c₁ + c₂ := by
      rw [← add_div, lt_div_iff₀ (by positivity)] at a2
      linarith
    obtain ⟨hw1, hw2, -, -⟩ := w_facts h1 h2
    have hlo : (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) < τ := by
      rcases le_total 1 √(φ₂ / φ₁) with m | m
      · rw [max_eq_right m]
        have hq : √(φ₂ / φ₁) ^ 2 * φ₁ = φ₂ := by
          rw [Real.sq_sqrt (by positivity)]; field_simp
        have a : ((c₁ + c₂) * √(φ₂ / φ₁)) ^ 2 < (2 * τ) ^ 2 := by
          have : ((c₁ + c₂) * √(φ₂ / φ₁)) ^ 2 * φ₁ < (2 * τ) ^ 2 * φ₁ := by
            calc ((c₁ + c₂) * √(φ₂ / φ₁)) ^ 2 * φ₁
                = (c₁ + c₂) ^ 2 * (√(φ₂ / φ₁) ^ 2 * φ₁) := by ring
              _ = φ₂ * (c₁ + c₂) ^ 2 := by rw [hq]; ring
              _ = 4 * φ₁ * τ ^ 2 * ξ := hξ
              _ < (2 * τ) ^ 2 * φ₁ := by nlinarith [mul_pos h1 (pow_pos hτ 2)]
          exact lt_of_mul_lt_mul_right this h1.le
        have b : (c₁ + c₂) * √(φ₂ / φ₁) < 2 * τ := by
          by_contra h
          push Not at h
          have := pow_le_pow_left₀ (by positivity) h 2
          linarith
        linarith
      · rw [max_eq_left m]; linarith
    have hhi : τ < (c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁)) := by
      have t1 : φ₁ * (2 * τ - (c₁ + c₂)) ^ 2 < φ₁ * ((c₁ + c₂) * √((φ₁ + φ₂) / φ₁)) ^ 2 := by
        have e : φ₁ * ((c₁ + c₂) * √((φ₁ + φ₂) / φ₁)) ^ 2 = (c₁ + c₂) ^ 2 * (φ₁ + φ₂) := by
          calc φ₁ * ((c₁ + c₂) * √((φ₁ + φ₂) / φ₁)) ^ 2
              = (c₁ + c₂) ^ 2 * (φ₁ * √((φ₁ + φ₂) / φ₁) ^ 2) := by ring
            _ = (c₁ + c₂) ^ 2 * (φ₁ + φ₂) := by rw [hw2]
        rw [e]
        have := mul_lt_mul_of_pos_left s3 (by positivity : (0 : ℝ) < 4 * φ₁ * τ)
        nlinarith
      have t2 := lt_of_mul_lt_mul_left t1 h1.le
      have t3 : 2 * τ - (c₁ + c₂) < (c₁ + c₂) * √((φ₁ + φ₂) / φ₁) := by
        by_contra h
        push Not at h
        have := pow_le_pow_left₀ (by positivity) h 2
        linarith
      linarith
    rw [case_ii h1 h2 hc1 hc2 hτ hκ hT hlo hhi, ← hrv, max_eq_right hr0.le, and_comm]
  · -- no transfer
    have hr0 : r = 0 := by
      rw [hr]; unfold transfer4
      rw [ite_eq_right (fun h => P ((cond4_iff h1 h2 hc1 hc2 hτ).mp h))]
    subst hr0
    simp only [sub_zero, add_zero] at a1 a2 a3
    have hκ := hot_of_δ h1 h2 hc1 hc2 a3
    have hr' : (φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
        (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ (by positivity)]
      push Not at P
      linarith
    exact none_mid h1 h2 hc1 hc2 hτ hκ hT a1 a2 hr'

/-- **Theorem 4** with the agencies exchanged: the ICT agency gives. -/
theorem theorem4_swap (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hr : r = transfer4 φ₂ φ₁ c₂ c₁ τ)
    (a1 : δ φ₂ φ₁ (c₂ - r) (c₁ + r) < τ) (a2 : τ < δ φ₂ φ₁ (c₂ - r) (c₁ + r) + (c₂ - r))
    (a3 : c₁ + r < δ φ₂ φ₁ (c₂ - r) (c₁ + r)) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ x = 0 ∧ y = r := by
  rw [Equilibrium.swap_iff, theorem4 h2 h1 hc2 hc1 hτ hT.swap hr a1 a2 a3, and_comm]

end main

end Scdg
