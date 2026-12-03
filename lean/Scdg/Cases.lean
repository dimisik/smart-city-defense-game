import Mathlib
import Scdg.Core

/-!
Step 4 of the proof of Theorem 5: the donor's best transfers in cases (i) to (iv).
-/

namespace Scdg

section cases
variable {φ₁ φ₂ c₁ c₂ τ : ℝ} {T : ℝ → ℝ → ℝ} {x y r : ℝ}

/-- A function with its only minimum at `r < R` (or growing from `0` on, if `r < 0`). -/
lemma argmin_iff {F : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hr : r < R)
    (A : ∀ x, 0 ≤ x → x ≤ R → x ≠ r → F r < F x) (B : r < 0 → ∀ x, 0 < x → x ≤ R → F 0 < F x) :
    (0 ≤ x ∧ x ≤ R ∧ ∀ x', 0 ≤ x' → x' ≤ R → F x ≤ F x') ↔ x = max 0 r := by
  rcases lt_or_ge r 0 with h | h
  · rw [max_eq_left h.le]
    constructor
    · rintro ⟨a, b, c⟩
      by_contra hne
      exact absurd (c 0 le_rfl hR.le) (not_le.mpr (B h x (lt_of_le_of_ne a (Ne.symm hne)) b))
    · rintro rfl
      refine ⟨le_rfl, hR.le, fun x' a b => ?_⟩
      rcases a.lt_or_eq with a | a
      · exact (B h x' a b).le
      · rw [← a]
  · rw [max_eq_right h]
    constructor
    · rintro ⟨a, b, c⟩
      by_contra hne
      exact absurd (c r h hr.le) (not_le.mpr (A x a b hne))
    · rintro rfl
      refine ⟨h, hr.le, fun x' a b => ?_⟩
      by_cases e : x' = x
      · rw [e]
      · exact (A x' a b e).le

lemma cold_net (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < c₁ - r) (h4 : 0 < c₂ + r) :
    cold φ₁ φ₂ (c₁ - r) (c₂ + r) τ
      = vq (τ / (c₁ + c₂)) (φ₂ / φ₁) (σ φ₁ φ₂ (c₁ - r) (c₂ + r)) := by
  rw [cold_eq h1 h2 h3 h4]
  congr 2
  ring

lemma σ_net_lt {r' : ℝ} (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h4 : 0 < c₂ + r) (h3 : 0 < c₁ - r')
    (h : r < r') : σ φ₁ φ₂ (c₁ - r) (c₂ + r) < σ φ₁ φ₂ (c₁ - r') (c₂ + r') :=
  σ_lt h1 h2 h4 h3 (by linarith) (by linarith)

/-- If the attack on the donor is smallest at `r`, the equilibrium transfer is `max 0 r`. -/
lemma unique_transfer (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (h3 : 0 < c₁ - r) (h4 : 0 < c₂ + r)
    (hγ : σ φ₁ φ₂ (c₁ - r) (c₂ + r) < φ₂ / φ₁)
    (A : ∀ q, 0 < q → q ≠ σ φ₁ φ₂ (c₁ - r) (c₂ + r) →
      vq (τ / (c₁ + c₂)) (φ₂ / φ₁) (σ φ₁ φ₂ (c₁ - r) (c₂ + r)) < vq (τ / (c₁ + c₂)) (φ₂ / φ₁) q)
    (B : ∀ q q', σ φ₁ φ₂ (c₁ - r) (c₂ + r) ≤ q → q < q' →
      vq (τ / (c₁ + c₂)) (φ₂ / φ₁) q < vq (τ / (c₁ + c₂)) (φ₂ / φ₁) q') :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔ y = 0 ∧ x = max 0 r := by
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have hrR : r < rbar φ₁ φ₂ c₁ c₂ := by
    by_contra hc
    push Not at hc
    have e := σ_tie h1 h2 (by linarith) (by linarith)
      ((tie_iff (c₁ := c₁) (c₂ := c₂) h1 h2 (by linarith) (by linarith)).mpr rfl)
    rcases hc.lt_or_eq with hc | hc
    · have := σ_net_lt (φ₁ := φ₁) (φ₂ := φ₂) (c₁ := c₁) (c₂ := c₂) h1 h2
        (by linarith) h3 hc
      linarith
    · rw [hc] at e; linarith
  rw [core h1 h2 hc1 hc2 hτ hκ hT]
  refine and_congr_right fun hy => ?_
  have key := argmin_iff (x := x) (r := r)
    (F := fun z => cold φ₁ φ₂ (c₁ - z) (c₂ + z) τ) hR0 hrR ?_ ?_
  · rw [← key]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hxlt : x < rbar φ₁ φ₂ c₁ c₂ := by
      rw [key.mp h]; exact max_lt hR0 hrR
    have := (before h1 h2 hτ hT h.1 (by linarith) le_rfl hc2 (by linarith)).1
    simpa using this
  · intro z a b hne
    rw [cold_net h1 h2 h3 h4, cold_net h1 h2 (by linarith) (by linarith)]
    refine A _ (σ_pos h1 h2 (by linarith) (by linarith)) ?_
    rcases lt_or_gt_of_ne hne with l | l
    · exact (σ_net_lt h1 h2 (by linarith) h3 l).ne
    · exact (σ_net_lt h1 h2 h4 (by linarith) l).ne'
  · intro hr0 z a b
    show cold φ₁ φ₂ (c₁ - 0) (c₂ + 0) τ < cold φ₁ φ₂ (c₁ - z) (c₂ + z) τ
    rw [cold_net h1 h2 (by linarith) (by linarith), cold_net h1 h2 (by linarith) (by linarith)]
    exact B _ _ (σ_net_lt h1 h2 h4 (by linarith) hr0).le
      (σ_net_lt h1 h2 (by linarith) (by linarith) a)

/-- **Theorem 5, case (i).** -/
theorem case_i (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hs : (c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁)) ≤ τ) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      y = 0 ∧ x = max 0 ((c₁ - c₂) / 2 - (c₁ + c₂) / 2 * √(φ₁ / (φ₁ + φ₂))) := by
  have hC : 0 < c₁ + c₂ := by positivity
  set γ := φ₂ / φ₁ with hγdef
  have hγ : 0 < γ := by positivity
  have hφ : φ₂ = γ * φ₁ := by rw [hγdef]; field_simp
  have e1 : (φ₁ + φ₂) / φ₁ = 1 + γ := by rw [hφ]; field_simp
  set w := √(1 + γ) with hw
  have hw2 : w ^ 2 = 1 + γ := Real.sq_sqrt (by positivity)
  have hw1 : 1 < w := by
    rw [hw, Real.lt_sqrt (by norm_num)]; linarith
  have e2 : √(φ₁ / (φ₁ + φ₂)) = 1 / w := by
    have : φ₁ / (φ₁ + φ₂) = (1 + γ)⁻¹ := by rw [hφ]; field_simp
    rw [this, Real.sqrt_inv, one_div]
  rw [e1] at hs
  rw [e2]
  set r := (c₁ - c₂) / 2 - (c₁ + c₂) / 2 * (1 / w) with hr
  have d1 : c₁ - r = (c₁ + c₂) / 2 * ((w + 1) / w) := by rw [hr]; field_simp; ring
  have d2 : c₂ + r = (c₁ + c₂) / 2 * ((w - 1) / w) := by rw [hr]; field_simp; ring
  have w1 : 0 < w - 1 := by linarith
  have p1 : 0 < c₁ - r := by rw [d1]; positivity
  have p2 : 0 < c₂ + r := by rw [d2]; positivity
  have hq : σ φ₁ φ₂ (c₁ - r) (c₂ + r) = w - 1 := by
    apply σ_eq_of_sq h1 h2 p1 p2 w1
    rw [d1, d2, hφ, show γ = w ^ 2 - 1 by linarith]
    field_simp
    ring
  have hγb : γ = (w - 1) ^ 2 + 2 * (w - 1) := by nlinarith
  have hsb : 1 + (w - 1) / 2 ≤ τ / (c₁ + c₂) := by
    rw [le_div_iff₀ hC]; nlinarith
  refine unique_transfer h1 h2 hc1 hc2 hτ hκ hT p1 p2 ?_ ?_ ?_
  · rw [hq]; nlinarith
  · intro q hq0 hne
    rw [hq] at hne ⊢
    exact caseI_min w1 hγb hsb hq0 hne
  · intro q q' ha hb
    rw [hq] at ha
    exact caseI_right w1 hγb hsb ha hb

/-- **Theorem 5, case (ii).** -/
theorem case_ii (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hlo : (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁) < τ)
    (hhi : τ < (c₁ + c₂) / 2 * (1 + √((φ₁ + φ₂) / φ₁))) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      y = 0 ∧ x = max 0 ((φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) * c₁ - c₂) /
        (1 + φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2))) := by
  have hC : 0 < c₁ + c₂ := by positivity
  set γ := φ₂ / φ₁ with hγdef
  have hγ : 0 < γ := by positivity
  have hφ : φ₂ = γ * φ₁ := by rw [hγdef]; field_simp
  have e1 : (φ₁ + φ₂) / φ₁ = 1 + γ := by rw [hφ]; field_simp
  rw [e1] at hhi
  set s := τ / (c₁ + c₂) with hs
  have hs0 : 0 < s := by positivity
  have hτs : τ = s * (c₁ + c₂) := by rw [hs]; field_simp
  have l1 : 1 < 2 * s := by
    have : (c₁ + c₂) / 2 * 1 ≤ (c₁ + c₂) / 2 * max 1 √γ := by gcongr; exact le_max_left _ _
    have : 1 * (c₁ + c₂) < 2 * s * (c₁ + c₂) := by nlinarith
    exact lt_of_mul_lt_mul_right this hC.le
  have l2 : √γ < 2 * s := by
    have : (c₁ + c₂) / 2 * √γ ≤ (c₁ + c₂) / 2 * max 1 √γ := by gcongr; exact le_max_right _ _
    have : √γ * (c₁ + c₂) < 2 * s * (c₁ + c₂) := by nlinarith
    exact lt_of_mul_lt_mul_right this hC.le
  have l3 : 2 * s - 1 < √(1 + γ) := by
    have : (2 * s - 1) * (c₁ + c₂) < √(1 + γ) * (c₁ + c₂) := by nlinarith
    exact lt_of_mul_lt_mul_right this hC.le
  have g1 : γ < 4 * s ^ 2 := by
    have := (Real.sqrt_lt' (by linarith)).mp l2
    nlinarith
  have g2 : 4 * s ^ 2 - 4 * s < γ := by
    have := (Real.lt_sqrt (by linarith)).mp l3
    nlinarith
  have eξ : φ₂ * (c₁ + c₂) ^ 2 / (4 * φ₁ * τ ^ 2) = γ / (4 * s ^ 2) := by
    rw [hφ, hτs]; field_simp
  rw [eξ]
  set ξ := γ / (4 * s ^ 2) with hξ
  have hξ0 : 0 < ξ := by positivity
  set r := (ξ * c₁ - c₂) / (1 + ξ) with hr
  have d1 : c₁ - r = (c₁ + c₂) / (1 + ξ) := by rw [hr]; field_simp; ring
  have d2 : c₂ + r = ξ * (c₁ + c₂) / (1 + ξ) := by rw [hr]; field_simp; ring
  have p1 : 0 < c₁ - r := by rw [d1]; positivity
  have p2 : 0 < c₂ + r := by rw [d2]; positivity
  have hq : σ φ₁ φ₂ (c₁ - r) (c₂ + r) = γ / (2 * s) := by
    apply σ_eq_of_sq h1 h2 p1 p2 (by positivity)
    rw [d1, d2, hφ, hξ]
    field_simp
    ring
  refine unique_transfer h1 h2 hc1 hc2 hτ hκ hT p1 p2 ?_ ?_ ?_
  · rw [hq, div_lt_iff₀ (by positivity)]; nlinarith
  · intro q hq0 hne
    rw [hq] at hne ⊢
    exact caseII_min hs0 hγ g1 g2 hq0 hne
  · intro q q' ha hb
    rw [hq] at ha
    exact caseII_right hs0 hγ g1 g2 ha hb

/-- **Theorem 5, case (iii).** -/
theorem case_iii (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hlo : φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ) (hhi : τ ≤ (c₁ + c₂) / 2) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      y = 0 ∧ x = rbar φ₁ φ₂ c₁ c₂ ∧ T x 0 = τ - min τ (c₂ + x) := by
  have hC : 0 < c₁ + c₂ := by positivity
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have s1 : 2 * (τ / (c₁ + c₂)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hC]; linarith
  have s2 : φ₂ / φ₁ ≤ τ / (c₁ + c₂) * (1 + φ₂ / φ₁) := by
    rw [div_le_iff₀ (by positivity)] at hlo
    have e : τ / (c₁ + c₂) * (1 + φ₂ / φ₁) = τ * (φ₁ + φ₂) / ((c₁ + c₂) * φ₁) := by field_simp
    rw [e, div_le_div_iff₀ h1 (by positivity)]
    nlinarith
  have anti : ∀ a b, 0 ≤ a → a < b → b ≤ rbar φ₁ φ₂ c₁ c₂ →
      cold φ₁ φ₂ (c₁ - b) (c₂ + b) τ < cold φ₁ φ₂ (c₁ - a) (c₂ + a) τ := by
    intro a b ha hab hb
    rw [cold_net h1 h2 (by linarith) (by linarith), cold_net h1 h2 (by linarith) (by linarith)]
    refine caseIII_anti (by positivity) (by positivity) s1 s2
      (σ_pos h1 h2 (by linarith) (by linarith))
      (σ_net_lt h1 h2 (by linarith) (by linarith) hab) ?_
    rcases hb.lt_or_eq with hb | hb
    · exact (σ_lt_ratio h1 h2 (by linarith) (by linarith)
        ((hot_iff h1 h2 (by linarith) (by linarith)).mpr hb)).le
    · exact (σ_tie h1 h2 (by linarith) (by linarith)
        ((tie_iff h1 h2 (by linarith) (by linarith)).mpr hb)).le
  rw [core h1 h2 hc1 hc2 hτ hκ hT]
  refine and_congr_right fun hy => ?_
  constructor
  · rintro ⟨⟨a, b, c⟩, hV⟩
    have hx : x = rbar φ₁ φ₂ c₁ c₂ := by
      by_contra hne
      have hlt := lt_of_le_of_ne b hne
      exact absurd (c _ hR0.le le_rfl) (not_le.mpr (anti x _ a hlt le_rfl))
    exact ⟨hx, (tie_first h1 h2 (by linarith) (by linarith)
      ((tie_iff h1 h2 (by linarith) (by linarith)).mpr hx) (by linarith)).mp hV⟩
  · rintro ⟨hx, hV⟩
    refine ⟨⟨by linarith, hx.le, fun x' a b => ?_⟩, ?_⟩
    · rcases b.lt_or_eq with b | b
      · have := anti x' _ a b le_rfl
        rw [← hx] at this
        exact this.le
      · rw [b, hx]
    · exact (tie_first h1 h2 (by linarith) (by linarith)
        ((tie_iff h1 h2 (by linarith) (by linarith)).mpr hx) (by linarith)).mpr hV

/-- **Theorem 5, case (iv).** Every transfer that keeps the TO away from the donor. At the tie point
`rbar` this also needs the TO to attack game 2 only. -/
theorem case_iv (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hs : τ ≤ (c₁ + c₂) / 2 * max 1 √(φ₂ / φ₁))
    (hn : ¬ (φ₂ ≤ φ₁ ∧ φ₂ * (c₁ + c₂) / (φ₁ + φ₂) ≤ τ ∧ τ ≤ (c₁ + c₂) / 2)) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      y = 0 ∧ ((0 ≤ x ∧ x < rbar φ₁ φ₂ c₁ c₂ ∧ φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - x) * (c₂ + x)) ∨
        (x = rbar φ₁ φ₂ c₁ c₂ ∧ φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - x) * (c₂ + x) ∧ T x 0 = 0) ∨
        (x = 0 ∧ ∀ r, 0 ≤ r → r < rbar φ₁ φ₂ c₁ c₂ → φ₂ * (c₁ - r) * (c₂ + r) < φ₁ * τ ^ 2)) := by
  have hC : 0 < c₁ + c₂ := by positivity
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have hs0 : 0 < τ / (c₁ + c₂) := by positivity
  have hγ : 0 < φ₂ / φ₁ := by positivity
  have hτs : τ = τ / (c₁ + c₂) * (c₁ + c₂) := by field_simp
  -- the case conditions for `s = τ / C`
  have a1 : 2 * (τ / (c₁ + c₂)) ≤ 1 ∨ 4 * (τ / (c₁ + c₂)) ^ 2 ≤ φ₂ / φ₁ := by
    rcases le_total √(φ₂ / φ₁) 1 with m | m
    · left
      rw [max_eq_left m] at hs
      rw [← mul_div_assoc, div_le_one hC]; linarith
    · right
      rw [max_eq_right m] at hs
      have : 2 * (τ / (c₁ + c₂)) ≤ √(φ₂ / φ₁) := by
        rw [← mul_div_assoc, div_le_iff₀ hC]; linarith
      have := (Real.le_sqrt' (by positivity)).mp this
      nlinarith
  have a2 : ¬ (φ₂ / φ₁ ≤ 1 ∧ 2 * (τ / (c₁ + c₂)) ≤ 1 ∧
      φ₂ / φ₁ ≤ τ / (c₁ + c₂) * (1 + φ₂ / φ₁)) := by
    rintro ⟨b1, b2, b3⟩
    apply hn
    refine ⟨(div_le_one h1).mp b1, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have e : τ / (c₁ + c₂) * (1 + φ₂ / φ₁) = τ * (φ₁ + φ₂) / ((c₁ + c₂) * φ₁) := by field_simp
      rw [e, div_le_div_iff₀ h1 (by positivity)] at b3
      have : φ₂ * (c₁ + c₂) * φ₁ ≤ τ * (φ₁ + φ₂) * φ₁ := by nlinarith
      exact le_of_mul_le_mul_right this h1
    · rw [← mul_div_assoc, div_le_one hC] at b2; linarith
  obtain ⟨f, hf0, hfγ, hf⟩ := caseIV_exists hs0 hγ a1 a2
  -- safe at the tie point means `τ ≤ d₂`
  have only2 : x = rbar φ₁ φ₂ c₁ c₂ → φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - x) * (c₂ + x) →
      (T x 0 / (c₁ - x) = cold φ₁ φ₂ (c₁ - x) (c₂ + x) τ ↔ T x 0 = 0) := by
    intro b sx
    have t := (tie_iff (c₁ := c₁) (c₂ := c₂) h1 h2 (by linarith) (by linarith)).mpr b
    have t' := (div_eq_div_iff (by linarith) (by linarith)).mp t
    have l : φ₁ * τ ^ 2 ≤ φ₁ * (c₂ + x) ^ 2 := by nlinarith
    have l' := abs_le_of_sq_le_sq' (le_of_mul_le_mul_left l h1) (by linarith)
    rw [tie_first h1 h2 (by linarith) (by linarith) t (by linarith [l'.2]), min_eq_left l'.2,
      sub_self]
  have safe : ∀ r, 0 < c₁ - r → (cold φ₁ φ₂ (c₁ - r) (c₂ + r) τ = 0 ↔
      φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - r) * (c₂ + r)) := fun r h => cold_eq_zero h1 h hτ
  have nn : ∀ r, 0 ≤ cold φ₁ φ₂ (c₁ - r) (c₂ + r) τ := fun r => le_max_left _ _
  rw [core h1 h2 hc1 hc2 hτ hκ hT]
  refine and_congr_right fun hy => ?_
  by_cases hex : ∃ r, 0 ≤ r ∧ r < rbar φ₁ φ₂ c₁ c₂ ∧ φ₁ * τ ^ 2 ≤ φ₂ * (c₁ - r) * (c₂ + r)
  · -- some transfer protects the donor completely
    obtain ⟨r₀, r0, rR, rs⟩ := hex
    have z0 := (safe r₀ (by linarith)).mpr rs
    constructor
    · rintro ⟨⟨a, b, c⟩, hV⟩
      have zx : cold φ₁ φ₂ (c₁ - x) (c₂ + x) τ = 0 :=
        le_antisymm (z0 ▸ c r₀ r0 rR.le) (nn x)
      have sx := (safe x (by linarith)).mp zx
      rcases b.lt_or_eq with b | b
      · exact Or.inl ⟨a, b, sx⟩
      · exact Or.inr (Or.inl ⟨b, sx, (only2 b sx).mp hV⟩)
    · rintro (⟨a, b, sx⟩ | ⟨b, sx, hV⟩ | ⟨b, hno⟩)
      · have zx := (safe x (by linarith)).mpr sx
        refine ⟨⟨a, b.le, fun x' _ _ => by rw [zx]; exact nn x'⟩, ?_⟩
        have := (before h1 h2 hτ hT a (by linarith) le_rfl hc2 (by linarith)).1
        simpa using this
      · have zx := (safe x (by linarith)).mpr sx
        exact ⟨⟨by linarith, b.le, fun x' _ _ => by rw [zx]; exact nn x'⟩, (only2 b sx).mpr hV⟩
      · exact absurd rs (not_le.mpr (hno r₀ r0 rR))
  · -- no transfer does: giving nothing is best
    push Not at hex
    -- the point `f` where the donor would be safe needs a negative transfer
    set rf := c₁ - φ₂ / φ₁ * (c₁ + c₂) / (φ₂ / φ₁ + f ^ 2) with hrf
    have d1 : c₁ - rf = φ₂ / φ₁ * (c₁ + c₂) / (φ₂ / φ₁ + f ^ 2) := by rw [hrf]; ring
    have d2 : c₂ + rf = f ^ 2 * (c₁ + c₂) / (φ₂ / φ₁ + f ^ 2) := by rw [hrf]; field_simp; ring
    have p1 : 0 < c₁ - rf := by rw [d1]; positivity
    have p2 : 0 < c₂ + rf := by rw [d2]; positivity
    have hqf : σ φ₁ φ₂ (c₁ - rf) (c₂ + rf) = f := by
      apply σ_eq_of_sq h1 h2 p1 p2 hf0
      rw [d1, d2]
      field_simp
    have zf : cold φ₁ φ₂ (c₁ - rf) (c₂ + rf) τ = 0 := by
      rw [cold_net h1 h2 p1 p2, hqf, vq_eq_zero hs0 hγ hf0]
      exact hf
    have sf := (safe rf p1).mp zf
    have rfR : rf < rbar φ₁ φ₂ c₁ c₂ := by
      rw [← hot_iff h1 h2 p1 p2]
      by_contra hc
      push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · have := σ_net_lt (φ₁ := φ₁) (φ₂ := φ₂) (c₁ := c₁) (c₂ := c₂) h1 h2 (by linarith) p1
          ((cold_iff h1 h2 p1 p2).mp hc)
        rw [hqf, σ_tie h1 h2 (by linarith) (by linarith)
          ((tie_iff (c₁ := c₁) (c₂ := c₂) h1 h2 (by linarith) (by linarith)).mpr rfl)] at this
        linarith
      · have := σ_tie h1 h2 p1 p2 hc.symm
        rw [hqf] at this
        linarith
    have rf0 : rf < 0 := by
      by_contra hc
      push Not at hc
      exact absurd sf (not_le.mpr (hex rf hc rfR))
    have q0 : f < σ φ₁ φ₂ (c₁ - 0) (c₂ + 0) := by
      rw [← hqf]; exact σ_net_lt h1 h2 p2 (by linarith) rf0
    have us : σ φ₁ φ₂ (c₁ - 0) (c₂ + 0)
        < ratio (τ / (c₁ + c₂)) (φ₂ / φ₁) (σ φ₁ φ₂ (c₁ - 0) (c₂ + 0)) := by
      by_contra hc
      push Not at hc
      rw [← vq_eq_zero hs0 hγ (hf0.trans q0), ← cold_net h1 h2 (by linarith) (by linarith),
        safe 0 (by linarith)] at hc
      exact absurd hc (not_le.mpr (hex 0 le_rfl hR0))
    have grow : ∀ z, 0 < z → z ≤ rbar φ₁ φ₂ c₁ c₂ →
        cold φ₁ φ₂ (c₁ - 0) (c₂ + 0) τ < cold φ₁ φ₂ (c₁ - z) (c₂ + z) τ := by
      intro z a b
      rw [cold_net h1 h2 (by linarith) (by linarith), cold_net h1 h2 (by linarith) (by linarith)]
      exact caseIV_right hs0 hγ hf0 hf q0 us (σ_net_lt h1 h2 (by linarith) (by linarith) a)
    constructor
    · rintro ⟨⟨a, b, c⟩, _⟩
      refine Or.inr (Or.inr ⟨?_, hex⟩)
      by_contra hne
      exact absurd (c 0 le_rfl hR0.le)
        (not_le.mpr (grow x (lt_of_le_of_ne a (Ne.symm hne)) b))
    · rintro (⟨a, b, sx⟩ | ⟨b, sx, _⟩ | ⟨rfl, _⟩)
      · exact absurd sx (not_le.mpr (hex x a b))
      · have := (safe x (by linarith)).mpr sx
        have g := grow x (by linarith) b.le
        linarith [nn 0]
      · refine ⟨⟨le_rfl, hR0.le, fun x' a b => ?_⟩, ?_⟩
        · rcases a.lt_or_eq with a | a
          · exact (grow x' a b).le
          · rw [← a]
        · have := (before h1 h2 hτ hT le_rfl hc1 le_rfl hc2 (by linarith)).1
          simpa using this

end cases
end Scdg
