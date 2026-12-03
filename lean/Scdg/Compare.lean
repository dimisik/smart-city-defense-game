import Mathlib

/-!
Inequalities for one real variable.

With `s = τ / (c₁ + c₂)`, `γ = φ₂ / φ₁` and `q = σ`, the attacks `cold` and `hot` become the
functions `vq` and `wq` of `q` alone.  This file finds the minimum of `vq` in each case of
Theorem 5 and shows that `wq` decreases.
-/

namespace Scdg

section real
variable {s γ q q' : ℝ}

/-- `τ / d₁` as a function of `q = σ`. -/
noncomputable def ratio (s γ q : ℝ) : ℝ := s + s / γ * q ^ 2

/-- `cold` as a function of `q = σ`. -/
noncomputable def vq (s γ q : ℝ) : ℝ := max 0 (min (ratio s γ q - q) (ratio s γ q / (1 + q)))

/-- `hot` as a function of `q = σ`. -/
noncomputable def wq (s γ q : ℝ) : ℝ :=
  γ / q * max (min (ratio s γ q / q) 1) (ratio s γ q / (1 + q))

lemma ratio_pos (hs : 0 < s) (hγ : 0 < γ) : 0 < ratio s γ q := by unfold ratio; positivity

/-- The slope that decides where `ratio / (1 + q)` grows. -/
lemma third_lt (hs : 0 < s) (hγ : 0 < γ) (hq : 0 < q) (h : q < q') (hb : γ < q + q' + q * q') :
    ratio s γ q / (1 + q) < ratio s γ q' / (1 + q') := by
  unfold ratio
  rw [div_lt_div_iff₀ (by linarith) (by linarith), ← sub_pos]
  have e : (s + s / γ * q' ^ 2) * (1 + q) - (s + s / γ * q ^ 2) * (1 + q')
      = s / γ * ((q' - q) * (q + q' + q * q' - γ)) := by
    field_simp; ring
  rw [e]
  have : 0 < q' - q := by linarith
  have : 0 < q + q' + q * q' - γ := by linarith
  positivity

lemma mid_le_third (hq : 0 < q) (h : ratio s γ q - q ≤ 1) :
    ratio s γ q - q ≤ ratio s γ q / (1 + q) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma third_le_mid (hq : 0 < q) (h : 1 ≤ ratio s γ q - q) :
    ratio s γ q / (1 + q) ≤ ratio s γ q - q := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma one_lt_third (hq : 0 < q) (h : 1 < ratio s γ q - q) : 1 < ratio s γ q / (1 + q) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- Beyond the minimum of `ratio - q`, the attack on the donor grows with the transfer. -/
lemma vq_lt_right (hs : 0 < s) (hγ : 0 < γ) (hq : 0 < q) (h : q < q')
    (hpos : 0 < ratio s γ q - q) (hc : γ ≤ 2 * s * q)
    (hor : ratio s γ q - q ≤ 1 ∨ γ < q + q' + q * q') : vq s γ q < vq s γ q' := by
  have hq' : 0 < q' := hq.trans h
  have mid : ratio s γ q - q < ratio s γ q' - q' := by
    unfold ratio
    rw [← sub_pos]
    have e : s + s / γ * q' ^ 2 - q' - (s + s / γ * q ^ 2 - q)
        = (q' - q) * (s * (q + q') - γ) / γ := by field_simp; ring
    rw [e]
    have : 0 < q' - q := by linarith
    have : 0 < s * (q + q') - γ := by nlinarith
    positivity
  have third : vq s γ q < ratio s γ q' / (1 + q') := by
    rcases hor with ho | ho
    · have l : vq s γ q ≤ ratio s γ q - q := max_le hpos.le (min_le_left _ _)
      rcases le_or_gt (ratio s γ q' - q') 1 with h1 | h1
      · linarith [mid_le_third hq' h1]
      · linarith [one_lt_third hq' h1]
    · have l : vq s γ q ≤ ratio s γ q / (1 + q) :=
        max_le (div_nonneg (ratio_pos hs hγ).le (by linarith)) (min_le_right _ _)
      linarith [third_lt hs hγ hq h ho]
  have l : vq s γ q ≤ ratio s γ q - q := max_le hpos.le (min_le_left _ _)
  exact lt_max_of_lt_right (lt_min (by linarith) third)

lemma vq_nonneg : 0 ≤ vq s γ q := le_max_left _ _

lemma vq_eq_zero (hs : 0 < s) (hγ : 0 < γ) (hq : 0 < q) : vq s γ q = 0 ↔ ratio s γ q ≤ q := by
  unfold vq
  rw [max_eq_left_iff, min_le_iff]
  have : 0 < ratio s γ q / (1 + q) := div_pos (ratio_pos hs hγ) (by linarith)
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

/-! Case (i): the TO is strong. Here `γ = b² + 2 b`. -/

lemma caseI_ratio {b : ℝ} (hb : 0 < b) (hγb : γ = b ^ 2 + 2 * b) (hs : 1 + b / 2 ≤ s) (q : ℝ) :
    1 + q ≤ ratio s γ q := by
  have hγ : 0 < γ := by rw [hγb]; positivity
  unfold ratio
  rw [← sub_nonneg]
  have e : s + s / γ * q ^ 2 - (1 + q)
      = (s - (1 + b / 2)) * (1 + q ^ 2 / γ) + (q - b) ^ 2 / (2 * b) := by
    rw [hγb]; field_simp; ring
  rw [e]
  have : 0 ≤ s - (1 + b / 2) := by linarith
  positivity

lemma caseI_vq {b : ℝ} (hb : 0 < b) (hγb : γ = b ^ 2 + 2 * b) (hs : 1 + b / 2 ≤ s) (hq : 0 < q) :
    vq s γ q = ratio s γ q / (1 + q) := by
  have hγ : 0 < γ := by rw [hγb]; positivity
  have h := caseI_ratio hb hγb hs q
  have hr : 0 < ratio s γ q := ratio_pos (by linarith) hγ
  unfold vq
  rw [min_eq_right (third_le_mid hq (by linarith)), max_eq_right]
  positivity

lemma caseI_min {b : ℝ} (hb : 0 < b) (hγb : γ = b ^ 2 + 2 * b) (hs : 1 + b / 2 ≤ s) (hq : 0 < q)
    (hne : q ≠ b) : vq s γ b < vq s γ q := by
  have hγ : 0 < γ := by rw [hγb]; positivity
  have hs0 : 0 < s := by linarith
  rw [caseI_vq hb hγb hs hb, caseI_vq hb hγb hs hq, div_lt_div_iff₀ (by linarith) (by linarith),
    ← sub_pos]
  have e : ratio s γ q * (1 + b) - ratio s γ b * (1 + q) = s / γ * ((1 + b) * (q - b) ^ 2) := by
    unfold ratio; rw [hγb]; field_simp; ring
  rw [e]
  have : 0 < (q - b) ^ 2 := by
    have : q - b ≠ 0 := sub_ne_zero.mpr hne
    positivity
  positivity

lemma caseI_right {b : ℝ} (hb : 0 < b) (hγb : γ = b ^ 2 + 2 * b) (hs : 1 + b / 2 ≤ s) (hq : b ≤ q)
    (h : q < q') : vq s γ q < vq s γ q' := by
  have hγ : 0 < γ := by rw [hγb]; positivity
  rw [caseI_vq hb hγb hs (by linarith), caseI_vq hb hγb hs (by linarith)]
  exact third_lt (by linarith) hγ (by linarith) h (by nlinarith)

/-! Case (ii): the TO is in between. The minimum is at `γ / (2 s)`. -/

lemma mid_eq (hs : 0 < s) (hγ : 0 < γ) (q : ℝ) :
    ratio s γ q - q = s - γ / (4 * s) + s / γ * (q - γ / (2 * s)) ^ 2 := by
  unfold ratio; field_simp; ring

lemma caseII_min (hs : 0 < s) (hγ : 0 < γ) (h1 : γ < 4 * s ^ 2) (h2 : 4 * s ^ 2 - 4 * s < γ)
    (hq : 0 < q) (hne : q ≠ γ / (2 * s)) : vq s γ (γ / (2 * s)) < vq s γ q := by
  have hc : 0 < γ / (2 * s) := by positivity
  have e0 : 0 < s - γ / (4 * s) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  have e1 : s - γ / (4 * s) < 1 := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]; nlinarith
  have hmid : s - γ / (4 * s) < ratio s γ q - q := by
    rw [mid_eq hs hγ q]
    have : 0 < (q - γ / (2 * s)) ^ 2 := by
      have : q - γ / (2 * s) ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have : 0 < s / γ * (q - γ / (2 * s)) ^ 2 := by positivity
    linarith
  have hl : vq s γ (γ / (2 * s)) ≤ s - γ / (4 * s) := by
    refine max_le e0.le ((min_le_left _ _).trans ?_)
    rw [mid_eq hs hγ]; simp
  refine lt_of_le_of_lt hl (lt_max_of_lt_right (lt_min hmid ?_))
  rcases le_or_gt (ratio s γ q - q) 1 with h | h
  · linarith [mid_le_third hq h]
  · linarith [one_lt_third hq h]

lemma caseII_right (hs : 0 < s) (hγ : 0 < γ) (h1 : γ < 4 * s ^ 2) (h2 : 4 * s ^ 2 - 4 * s < γ)
    (hq : γ / (2 * s) ≤ q) (h : q < q') : vq s γ q < vq s γ q' := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hc : γ ≤ 2 * s * q := by
    rw [div_le_iff₀ (by positivity)] at hq; linarith
  have e0 : 0 < s - γ / (4 * s) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  have hpos : 0 < ratio s γ q - q := by
    rw [mid_eq hs hγ q]; positivity
  refine vq_lt_right hs hγ hq0 h hpos hc ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hb' : 2 * q + q ^ 2 < γ := by nlinarith
  -- `s (γ - q²) > γ` from `ha`, and `s (γ - q²) ≤ γ` from `h2`
  have ha' : γ * (1 + q) < s * (γ + q ^ 2) := by
    unfold ratio at ha
    have : s / γ * q ^ 2 = s * q ^ 2 / γ := by ring
    rw [this] at ha
    have := mul_lt_mul_of_pos_right ha hγ
    have e : (s + s * q ^ 2 / γ - q) * γ = s * γ + s * q ^ 2 - q * γ := by field_simp
    rw [e] at this
    nlinarith
  have k1 : γ < s * (γ - q ^ 2) := by
    have hd : 0 < γ - q ^ 2 := by nlinarith
    have : γ * (γ + q ^ 2) ≤ γ * (1 + q) * (γ - q ^ 2) := by
      have : 0 ≤ γ * (q * (γ - 2 * q - q ^ 2)) := by
        have : 0 < γ - 2 * q - q ^ 2 := by linarith
        positivity
      nlinarith
    have k := mul_lt_mul_of_pos_right ha' hd
    have hp : 0 < γ + q ^ 2 := by positivity
    have : γ * (γ + q ^ 2) < s * (γ - q ^ 2) * (γ + q ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_right this hp.le
  have k2 : γ ^ 2 ≤ 4 * s ^ 2 * q ^ 2 := by nlinarith
  nlinarith

/-! Case (iii): the largest transfer is best. -/

lemma caseIII_anti (hs : 0 < s) (hγ : 0 < γ) (h1 : 2 * s ≤ 1) (h2 : γ ≤ s * (1 + γ))
    (hq : 0 < q) (h : q < q') (hq' : q' ≤ γ) : vq s γ q' < vq s γ q := by
  have mid : ratio s γ q' - q' < ratio s γ q - q := by
    unfold ratio
    rw [← sub_pos]
    have e : s + s / γ * q ^ 2 - q - (s + s / γ * q' ^ 2 - q')
        = (q' - q) * (γ - s * (q + q')) / γ := by field_simp; ring
    rw [e]
    have : 0 < q' - q := by linarith
    have : 0 < γ - s * (q + q') := by nlinarith
    positivity
  have end0 : 0 ≤ ratio s γ q' - q' := by
    unfold ratio
    have e : s + s / γ * q' ^ 2 - q'
        = (s * (1 + γ) - γ) + (γ - q') * (γ - s * (γ + q')) / γ := by field_simp; ring
    rw [e]
    have a1 : 0 ≤ γ - q' := by linarith
    have a2 : 0 ≤ γ - s * (γ + q') := by nlinarith
    have a3 : 0 ≤ s * (1 + γ) - γ := by linarith
    positivity
  have le1 : ratio s γ q - q ≤ 1 := by
    unfold ratio
    have : s / γ * q ^ 2 ≤ q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ]; nlinarith
    linarith
  have hv : vq s γ q = ratio s γ q - q := by
    unfold vq
    rw [min_eq_left (mid_le_third hq le1), max_eq_right (by linarith)]
  rw [hv]
  exact lt_of_le_of_lt (max_le end0 (min_le_left _ _)) mid

/-! Case (iv): the TO is weak. -/

/-- If the donor is safe at `f` but not at the later point `q`, then `γ ≤ q²`. -/
lemma caseIV_right {f : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hf : 0 < f) (hfs : ratio s γ f ≤ f)
    (hfq : f < q) (hqs : q < ratio s γ q) (h : q < q') : vq s γ q < vq s γ q' := by
  have hq : 0 < q := hf.trans hfq
  unfold ratio at hfs hqs
  have f1 : s * γ + s * f ^ 2 ≤ f * γ := by
    have := mul_le_mul_of_nonneg_right hfs hγ.le
    have e : (s + s / γ * f ^ 2) * γ = s * γ + s * f ^ 2 := by field_simp
    linarith
  have q1 : q * γ < s * γ + s * q ^ 2 := by
    have := mul_lt_mul_of_pos_right hqs hγ
    have e : (s + s / γ * q ^ 2) * γ = s * γ + s * q ^ 2 := by field_simp
    linarith
  -- the second root of the quadratic lies between `f` and `q`
  have c1 : γ < s * (f + q) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hfq.le) (sub_nonneg.mpr hc)]
  have c2 : γ ≤ 2 * s * q := by nlinarith
  have hqq : γ ≤ q ^ 2 := by
    by_contra hc
    push Not at hc
    -- product of the roots is `γ`, so `q² < γ` would put `q` below the geometric mean
    have g1 : γ ^ 2 ≥ 4 * s ^ 2 * γ := by nlinarith [sq_nonneg (2 * s * f - γ)]
    have g2 : 4 * s ^ 2 ≤ γ := by nlinarith
    nlinarith
  refine vq_lt_right hs hγ hq h ?_ c2 (Or.inr ?_)
  · unfold ratio; linarith
  · nlinarith

lemma caseIV_exists (hs : 0 < s) (hγ : 0 < γ) (h : 2 * s ≤ 1 ∨ 4 * s ^ 2 ≤ γ)
    (h3 : ¬ (γ ≤ 1 ∧ 2 * s ≤ 1 ∧ γ ≤ s * (1 + γ))) : ∃ f, 0 < f ∧ f < γ ∧ ratio s γ f ≤ f := by
  -- the donor is safe just before the tie point, or at the minimum of `ratio - q`
  by_cases ht : s * (1 + γ) < γ
  · have hf : 0 < s * (1 + γ) := by positivity
    refine ⟨s * (1 + γ), hf, ht, ?_⟩
    have : s / γ * (s * (1 + γ)) ^ 2 ≤ s * γ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ]
      nlinarith [mul_pos hf hs, mul_nonneg hs.le (mul_nonneg (sub_nonneg.mpr ht.le) (add_pos hγ hf).le)]
    unfold ratio
    linarith
  · push Not at ht
    have hs1 : 1 < 2 * s := by
      by_contra hc
      push Not at hc
      have : γ ≤ 1 := by nlinarith
      exact h3 ⟨this, hc, ht⟩
    have h4 : 4 * s ^ 2 ≤ γ := by
      rcases h with h | h
      · linarith
      · exact h
    refine ⟨γ / (2 * s), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
    · have := mid_eq hs hγ (γ / (2 * s))
      have e : s - γ / (4 * s) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (by positivity)]; nlinarith
      simp at this
      linarith

/-- At the tie point and with a TO stronger than both agencies, giving less is better. -/
lemma vq_lt_of_strong (hs : 0 < s) (hγ : 0 < γ) (hq : 0 < q) (h : q < γ) : vq s γ q < s := by
  refine max_lt hs (lt_of_le_of_lt (min_le_right _ _) ?_)
  rw [div_lt_iff₀ (by linarith)]
  unfold ratio
  have : s / γ * q ^ 2 < s * q := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hγ]
    nlinarith [mul_pos (mul_pos hs hq) (sub_pos.mpr h)]
  linarith

/-- Step 2: the receiver gains from every transfer up to the tie point. -/
lemma wq_anti (hs : 0 < s) (hγ : 0 < γ) (hq : 0 < q) (h : q < q') (hq' : q' ≤ γ) :
    wq s γ q' < wq s γ q := by
  have hq0' : 0 < q' := hq.trans h
  have a : γ / q' < γ / q := by
    rw [div_lt_div_iff₀ hq0' hq]; nlinarith
  have b : γ / q' * (ratio s γ q' / q') < γ / q * (ratio s γ q / q) := by
    have e : ∀ x : ℝ, 0 < x → γ / x * (ratio s γ x / x) = s + s * γ / x ^ 2 := by
      intro x hx; unfold ratio; field_simp; ring
    rw [e _ hq0', e _ hq]
    have : s * γ / q' ^ 2 < s * γ / q ^ 2 := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      nlinarith
    linarith
  have c : γ / q' * (ratio s γ q' / (1 + q')) < γ / q * (ratio s γ q / (1 + q)) := by
    rw [← sub_pos]
    have e : γ / q * (ratio s γ q / (1 + q)) - γ / q' * (ratio s γ q' / (1 + q'))
        = s * ((q' - q) * (γ * (1 + q + q') - q * q')) / (q * (1 + q) * (q' * (1 + q'))) := by
      unfold ratio; field_simp; ring
    rw [e]
    have : 0 < q' - q := by linarith
    have : 0 < γ * (1 + q + q') - q * q' := by nlinarith
    positivity
  unfold wq
  have p : 0 ≤ γ / q' := by positivity
  have p' : 0 ≤ γ / q := by positivity
  rw [mul_max_of_nonneg _ _ p, mul_max_of_nonneg _ _ p', mul_min_of_nonneg _ _ p,
    mul_min_of_nonneg _ _ p', mul_one, mul_one]
  exact max_lt_max (min_lt_min b a) c

end real
end Scdg
