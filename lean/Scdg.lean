import Mathlib

/-!
Stage 2 of the Smart City Defense Game: the TO's best split (Theorem 5).

Assumed, not proved: the many-target Colonel Blotto payoffs (Eq. 11), which are the
definition `UT` below.  Everything after it is proved.

How the proof works: the payoff curve `UT` lies below each of its tangent lines
(`tangent`).  At the claimed split the two slopes agree, or all budget is on game 2
and its slope is at least as large (`slopes`).  So moving budget from one game to
the other cannot pay (`best_split`).

Game 1 and game 2 are layers 1 and 2 of the paper.  `hot` is the assumption that
game 2 is at least as attractive as game 1; the other case is the same with the
games swapped.
-/

namespace Scdg

/-- TO payoff in one game of value `φ`: budget `x` against an agency with budget `d` (Eq. 11). -/
noncomputable def UT (φ d x : ℝ) : ℝ :=
  if x ≤ d then φ * x / (2 * d) else φ - φ * d / (2 * x)

/-- Its derivative, `m_i` in the proof of Theorem 5. -/
noncomputable def slope (φ d x : ℝ) : ℝ :=
  if x ≤ d then φ / (2 * d) else φ * d / (2 * x ^ 2)

/-- TO total payoff for the split `(t₁, t₂)`. -/
noncomputable def total (φ₁ φ₂ d₁ d₂ t₁ t₂ : ℝ) : ℝ := UT φ₁ d₁ t₁ + UT φ₂ d₂ t₂

/-- `δ`: the budget up to which the TO attacks game 2 only. -/
noncomputable def δ (φ₁ φ₂ d₁ d₂ : ℝ) : ℝ := Real.sqrt (φ₂ * d₁ * d₂ / φ₁)

/-- `σ`: the ratio `τ₂ / τ₁` of the best split when the TO is strong. -/
noncomputable def σ (φ₁ φ₂ d₁ d₂ : ℝ) : ℝ := Real.sqrt (φ₂ * d₂ / (φ₁ * d₁))

/-- `τ₁*`, the TO's best split; `τ₂* = τ - τ₁*`. -/
noncomputable def best₁ (φ₁ φ₂ d₁ d₂ τ : ℝ) : ℝ :=
  if τ ≤ δ φ₁ φ₂ d₁ d₂ then 0
  else if τ ≤ δ φ₁ φ₂ d₁ d₂ + d₁ then τ - δ φ₁ φ₂ d₁ d₂
  else τ / (1 + σ φ₁ φ₂ d₁ d₂)

/-- The payoff curve lies below each of its tangent lines. -/
lemma tangent {φ d a x : ℝ} (hφ : 0 < φ) (hd : 0 < d) (_hx : 0 ≤ x) :
    UT φ d x ≤ UT φ d a + slope φ d a * (x - a) := by
  rw [← sub_nonneg]
  rcases le_or_gt x d with hxd | hxd <;> rcases le_or_gt a d with had | had
  · simp only [UT, slope, hxd, had, ↓reduceIte]
    apply le_of_eq; field_simp; ring
  · have had' := not_le.mpr had
    simp only [UT, slope, hxd, had', ↓reduceIte]
    have ha : 0 < a := hd.trans had
    have e : φ - φ * d / (2 * a) + φ * d / (2 * a ^ 2) * (x - a) - φ * x / (2 * d)
        = φ * ((a - d) * (2 * a * d - (a + d) * x)) / (2 * a ^ 2 * d) := by
      field_simp; ring
    rw [e]
    have k : 0 ≤ 2 * a * d - (a + d) * x := by nlinarith
    have k2 : 0 ≤ a - d := by linarith
    positivity
  · have hxd' := not_le.mpr hxd
    simp only [UT, slope, hxd', had, ↓reduceIte]
    have hx : 0 < x := hd.trans hxd
    have e : φ * a / (2 * d) + φ / (2 * d) * (x - a) - (φ - φ * d / (2 * x))
        = φ * (x - d) ^ 2 / (2 * d * x) := by
      field_simp; ring
    rw [e]; positivity
  · have hxd' := not_le.mpr hxd
    have had' := not_le.mpr had
    simp only [UT, slope, hxd', had', ↓reduceIte]
    have hx : 0 < x := hd.trans hxd
    have ha : 0 < a := hd.trans had
    have e : φ - φ * d / (2 * a) + φ * d / (2 * a ^ 2) * (x - a) - (φ - φ * d / (2 * x))
        = φ * d * (x - a) ^ 2 / (2 * x * a ^ 2) := by
      field_simp; ring
    rw [e]; positivity

/-- Beyond `d` the tangent touches the curve at one point only. -/
lemma tangent_strict {φ d a x : ℝ} (hφ : 0 < φ) (hd : 0 < d) (_hx : 0 ≤ x) (ha : d < a)
    (hne : x ≠ a) : UT φ d x < UT φ d a + slope φ d a * (x - a) := by
  have ha0 : 0 < a := hd.trans ha
  unfold UT slope
  rw [← sub_pos, if_neg (not_le.mpr ha), if_neg (not_le.mpr ha)]
  split_ifs with h1
  · have e : φ - φ * d / (2 * a) + φ * d / (2 * a ^ 2) * (x - a) - φ * x / (2 * d)
        = φ * ((a - d) * (2 * a * d - (a + d) * x)) / (2 * a ^ 2 * d) := by
      field_simp; ring
    rw [e]
    have k : 0 < 2 * a * d - (a + d) * x := by nlinarith
    have k2 : 0 < a - d := by linarith
    positivity
  · push Not at h1
    have hx : 0 < x := hd.trans h1
    have e : φ - φ * d / (2 * a) + φ * d / (2 * a ^ 2) * (x - a) - (φ - φ * d / (2 * x))
        = φ * d * (x - a) ^ 2 / (2 * x * a ^ 2) := by
      field_simp; ring
    rw [e]
    have k : 0 < (x - a) ^ 2 := by
      have : x - a ≠ 0 := sub_ne_zero.mpr hne
      positivity
    positivity

section
variable {φ₁ φ₂ d₁ d₂ τ : ℝ}

/-- `δ` is positive. -/
lemma δ_pos (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) : 0 < δ φ₁ φ₂ d₁ d₂ :=
  Real.sqrt_pos.mpr (by positivity)

/-- The square of `δ`, without the square root and without division. -/
lemma δ_sq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    φ₁ * δ φ₁ φ₂ d₁ d₂ ^ 2 = φ₂ * d₁ * d₂ := by
  unfold δ; rw [Real.sq_sqrt (by positivity)]; field_simp

/-- `σ = δ / d₁`. -/
lemma σ_eq (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) :
    σ φ₁ φ₂ d₁ d₂ = δ φ₁ φ₂ d₁ d₂ / d₁ := by
  have hδ := δ_pos h1 h2 h3 h4
  have e := δ_sq h1 h2 h3 h4
  unfold σ
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  nlinarith

/-- If game 2 is the attractive one then `δ ≥ d₂`. -/
lemma d₂_le_δ (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (hot : φ₁ / d₁ ≤ φ₂ / d₂) : d₂ ≤ δ φ₁ φ₂ d₁ d₂ := by
  rw [div_le_div_iff₀ h3 h4] at hot
  unfold δ
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ h1]; nlinarith

/-- If game 2 is strictly more attractive then `δ > d₂`. -/
lemma d₂_lt_δ (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂)
    (hot : φ₁ / d₁ < φ₂ / d₂) : d₂ < δ φ₁ φ₂ d₁ d₂ := by
  rw [div_lt_div_iff₀ h3 h4] at hot
  unfold δ
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ h1]; nlinarith

/-- The first-order conditions: slopes agree, or everything goes to game 2. -/
lemma slopes (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hot : φ₁ / d₁ ≤ φ₂ / d₂) :
    let b := best₁ φ₁ φ₂ d₁ d₂ τ
    0 ≤ b ∧ b ≤ τ ∧
    ((b = 0 ∧ τ ≤ δ φ₁ φ₂ d₁ d₂ ∧ slope φ₁ d₁ b ≤ slope φ₂ d₂ (τ - b)) ∨
     (δ φ₁ φ₂ d₁ d₂ ≤ τ - b ∧ slope φ₁ d₁ b = slope φ₂ d₂ (τ - b))) := by
  intro b
  have hδ := δ_pos h1 h2 h3 h4
  have e := δ_sq h1 h2 h3 h4
  have hd := d₂_le_δ h1 h2 h3 h4 hot
  have hσ := σ_eq h1 h2 h3 h4
  have hot' := (div_le_div_iff₀ h3 h4).mp hot
  set D := δ φ₁ φ₂ d₁ d₂ with hD
  by_cases c1 : τ ≤ D
  · have hb : b = 0 := by simp [b, best₁, ← hD, c1]
    refine ⟨hb.ge, by linarith, Or.inl ⟨hb, c1, ?_⟩⟩
    rw [hb, sub_zero]
    unfold slope
    rw [if_pos h3.le]
    split_ifs with c
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : τ ^ 2 ≤ D ^ 2 := by nlinarith
      nlinarith
  · push Not at c1
    by_cases c2 : τ ≤ D + d₁
    · have hb : b = τ - D := by simp [b, best₁, ← hD, not_le.mpr c1, c2]
      have hb2 : τ - b = D := by rw [hb]; ring
      refine ⟨by linarith, by linarith, Or.inr ⟨hb2.ge, ?_⟩⟩
      rw [hb2]
      unfold slope
      rw [if_pos (by linarith : b ≤ d₁)]
      split_ifs with c
      · have hDd : D = d₂ := le_antisymm c hd
        rw [hDd] at e
        have : φ₁ * d₂ = φ₂ * d₁ := by
          have : (φ₁ * d₂ - φ₂ * d₁) * d₂ = 0 := by linarith [e]
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h h4.ne'
        rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
      · rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
    · push Not at c2
      have hb : b = τ / (1 + D / d₁) := by
        simp [b, best₁, ← hD, not_le.mpr c1, not_le.mpr c2, hσ]
      have hb' : b * (d₁ + D) = τ * d₁ := by rw [hb]; field_simp
      have hbpos : 0 < b := by rw [hb]; positivity
      have hb1 : d₁ < b := by
        by_contra hc
        push Not at hc
        have : b * (d₁ + D) ≤ d₁ * (d₁ + D) := mul_le_mul_of_nonneg_right hc (by positivity)
        nlinarith
      have hb2 : (τ - b) * d₁ = D * b := by linarith
      have hb3 : D < τ - b := by
        by_contra hc
        push Not at hc
        have : (τ - b) * d₁ ≤ D * d₁ := mul_le_mul_of_nonneg_right hc h3.le
        nlinarith
      refine ⟨hbpos.le, by linarith, Or.inr ⟨hb3.le, ?_⟩⟩
      unfold slope
      rw [if_neg (not_le.mpr hb1), if_neg (not_le.mpr (by linarith : d₂ < τ - b))]
      have hp : 0 < τ - b := by linarith
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have hx : τ - b = D * b / d₁ := by field_simp; linarith
      rw [hx]
      field_simp
      nlinarith [e]

/-- **Stage 2 of Theorem 5.**  No split of the budget pays the TO more. -/
theorem best_split (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hot : φ₁ / d₁ ≤ φ₂ / d₂) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hsum : t₁ + t₂ = τ) :
    total φ₁ φ₂ d₁ d₂ t₁ t₂
      ≤ total φ₁ φ₂ d₁ d₂ (best₁ φ₁ φ₂ d₁ d₂ τ) (τ - best₁ φ₁ φ₂ d₁ d₂ τ) := by
  obtain ⟨_, _, hs⟩ := slopes h1 h2 h3 h4 hτ hot
  have A := tangent (a := best₁ φ₁ φ₂ d₁ d₂ τ) h1 h3 ht1
  have B := tangent (a := τ - best₁ φ₁ φ₂ d₁ d₂ τ) h2 h4 ht2
  unfold total
  rcases hs with ⟨hb, _, hle⟩ | ⟨_, heq⟩
  · rw [hb] at A B hle ⊢
    have := mul_le_mul_of_nonneg_right hle ht1
    have hx : t₂ - (τ - 0) = -t₁ := by linarith
    rw [hx] at B
    nlinarith
  · rw [← heq] at B
    have hx : t₂ - (τ - best₁ φ₁ φ₂ d₁ d₂ τ) = -(t₁ - best₁ φ₁ φ₂ d₁ d₂ τ) := by linarith
    rw [hx] at B
    nlinarith

/-- Without a tie, that split is the only best one. -/
theorem best_split_unique (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < d₁) (h4 : 0 < d₂) (hτ : 0 < τ)
    (hot : φ₁ / d₁ < φ₂ / d₂) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hsum : t₁ + t₂ = τ)
    (hne : t₁ ≠ best₁ φ₁ φ₂ d₁ d₂ τ) :
    total φ₁ φ₂ d₁ d₂ t₁ t₂
      < total φ₁ φ₂ d₁ d₂ (best₁ φ₁ φ₂ d₁ d₂ τ) (τ - best₁ φ₁ φ₂ d₁ d₂ τ) := by
  obtain ⟨_, _, hs⟩ := slopes h1 h2 h3 h4 hτ hot.le
  have hd := d₂_lt_δ h1 h2 h3 h4 hot
  have A := tangent (a := best₁ φ₁ φ₂ d₁ d₂ τ) h1 h3 ht1
  have hne2 : t₂ ≠ τ - best₁ φ₁ φ₂ d₁ d₂ τ := fun h => hne (by linarith)
  have hx : t₂ - (τ - best₁ φ₁ φ₂ d₁ d₂ τ) = -(t₁ - best₁ φ₁ φ₂ d₁ d₂ τ) := by linarith
  unfold total
  rcases hs with ⟨hb, hle', hle⟩ | ⟨hδ, heq⟩
  · by_cases c : τ ≤ d₂
    · -- both slopes constant and different
      have B := tangent (a := τ - best₁ φ₁ φ₂ d₁ d₂ τ) h2 h4 ht2
      have hlt : slope φ₁ d₁ (best₁ φ₁ φ₂ d₁ d₂ τ) < slope φ₂ d₂ (τ - best₁ φ₁ φ₂ d₁ d₂ τ) := by
        rw [hb, sub_zero]
        unfold slope
        rw [if_pos h3.le, if_pos c, div_lt_div_iff₀ (by positivity) (by positivity)]
        have := (div_lt_div_iff₀ h3 h4).mp hot
        nlinarith
      have ht : 0 < t₁ := lt_of_le_of_ne ht1 (by rw [hb] at hne; exact hne.symm)
      rw [hx] at B
      rw [hb] at A B hlt ⊢
      have := mul_lt_mul_of_pos_right hlt ht
      nlinarith
    · push Not at c
      have B := tangent_strict (a := τ - best₁ φ₁ φ₂ d₁ d₂ τ) h2 h4 ht2
        (by rw [hb]; linarith) hne2
      rw [hx] at B
      rw [hb] at A B hle ⊢
      have := mul_le_mul_of_nonneg_right hle ht1
      nlinarith
  · have B := tangent_strict (a := τ - best₁ φ₁ φ₂ d₁ d₂ τ) h2 h4 ht2 (by linarith) hne2
    rw [hx, ← heq] at B
    nlinarith

/-- At a tie with `τ ≤ d₁ + d₂`, all splits with `τᵢ ≤ dᵢ` pay the same. -/
theorem tie (h3 : 0 < d₁) (h4 : 0 < d₂) (hot : φ₁ / d₁ = φ₂ / d₂)
    {t₁ t₂ s₁ s₂ : ℝ} (a1 : t₁ ≤ d₁) (a2 : t₂ ≤ d₂) (b1 : s₁ ≤ d₁) (b2 : s₂ ≤ d₂)
    (ht : t₁ + t₂ = τ) (hs : s₁ + s₂ = τ) :
    total φ₁ φ₂ d₁ d₂ t₁ t₂ = total φ₁ φ₂ d₁ d₂ s₁ s₂ := by
  unfold total UT
  rw [if_pos a1, if_pos a2, if_pos b1, if_pos b2]
  have r1 : ∀ x : ℝ, φ₁ * x / (2 * d₁) = φ₁ / d₁ * x / 2 := fun x => by field_simp
  have r2 : ∀ x : ℝ, φ₂ * x / (2 * d₂) = φ₂ / d₂ * x / 2 := fun x => by field_simp
  rw [r1, r1, r2, r2, hot]
  have : t₂ = s₁ + s₂ - t₁ := by linarith
  rw [this]; ring

end

end Scdg

#print axioms Scdg.best_split
#print axioms Scdg.best_split_unique
#print axioms Scdg.tie
