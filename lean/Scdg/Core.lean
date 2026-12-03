import Mathlib
import Scdg.Link

/-!
Stage 1: what an equilibrium is, and Steps 1-3 of the proof of Theorem 5.

`core` says that the equilibria are exactly: the receiver gives nothing back, and the donor picks
a transfer up to the tie point `rbar` that makes the attack on itself as small as possible.
-/

namespace Scdg

section game
variable (φ₁ φ₂ c₁ c₂ τ : ℝ) (T : ℝ → ℝ → ℝ)

/-- `T x y` is the TO's budget for game 1 after the transfers `x = r^{1→2}` and `y = r^{2→1}`.
`Plays T` says that the TO plays a best split after all transfers. -/
def Plays : Prop := ∀ x y, 0 ≤ x → x < c₁ → 0 ≤ y → y < c₂ →
  IsBest φ₁ φ₂ (c₁ - (x - y)) (c₂ + (x - y)) τ (T x y)

/-- Payoff of the ESA. -/
noncomputable def esa (x y : ℝ) : ℝ := φ₁ - UT φ₁ (c₁ - (x - y)) (T x y)

/-- Payoff of the ICT agency. -/
noncomputable def ict (x y : ℝ) : ℝ := φ₂ - UT φ₂ (c₂ + (x - y)) (τ - T x y)

/-- The transfers `x` and `y` are a stage 1 equilibrium, given the TO's strategy `T`. -/
def Equilibrium (x y : ℝ) : Prop :=
  (0 ≤ x ∧ x < c₁ ∧ 0 ≤ y ∧ y < c₂) ∧
  (∀ x', 0 ≤ x' → x' < c₁ → esa φ₁ c₁ T x' y ≤ esa φ₁ c₁ T x y) ∧
  (∀ y', 0 ≤ y' → y' < c₂ → ict φ₂ c₂ τ T x y' ≤ ict φ₂ c₂ τ T x y)

/-- The transfer after which both games are equally attractive. -/
noncomputable def rbar : ℝ := (φ₂ * c₁ - φ₁ * c₂) / (φ₁ + φ₂)

end game

section core
variable {φ₁ φ₂ c₁ c₂ τ : ℝ} {T : ℝ → ℝ → ℝ} {x y r : ℝ}

lemma hot_iff (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < c₁ - r) (h4 : 0 < c₂ + r) :
    φ₁ / (c₁ - r) < φ₂ / (c₂ + r) ↔ r < rbar φ₁ φ₂ c₁ c₂ := by
  unfold rbar
  rw [div_lt_div_iff₀ h3 h4, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma tie_iff (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < c₁ - r) (h4 : 0 < c₂ + r) :
    φ₁ / (c₁ - r) = φ₂ / (c₂ + r) ↔ r = rbar φ₁ φ₂ c₁ c₂ := by
  unfold rbar
  rw [div_eq_div_iff h3.ne' h4.ne', eq_div_iff (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma cold_iff (h1 : 0 < φ₁) (h2 : 0 < φ₂) (h3 : 0 < c₁ - r) (h4 : 0 < c₂ + r) :
    φ₂ / (c₂ + r) < φ₁ / (c₁ - r) ↔ rbar φ₁ φ₂ c₁ c₂ < r := by
  unfold rbar
  rw [div_lt_div_iff₀ h4 h3, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma rbar_lt (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) :
    rbar φ₁ φ₂ c₁ c₂ < c₁ := by
  unfold rbar; rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos h1 hc1, mul_pos h1 hc2]

lemma neg_lt_rbar (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) :
    -c₂ < rbar φ₁ φ₂ c₁ c₂ := by
  unfold rbar; rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_pos h2 hc1, mul_pos h2 hc2]

lemma rbar_pos (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hκ : φ₁ / c₁ < φ₂ / c₂) : 0 < rbar φ₁ φ₂ c₁ c₂ := by
  exact (hot_iff (c₁ := c₁) (c₂ := c₂) (r := 0) h1 h2 (by linarith) (by linarith)).mp
    (by simpa using hκ)

/-- Comparing payoffs is comparing the relative attacks. -/
lemma equilibrium_iff (h1 : 0 < φ₁) (h2 : 0 < φ₂) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      (0 ≤ x ∧ x < c₁ ∧ 0 ≤ y ∧ y < c₂) ∧
      (∀ x', 0 ≤ x' → x' < c₁ → T x y / (c₁ - (x - y)) ≤ T x' y / (c₁ - (x' - y))) ∧
      (∀ y', 0 ≤ y' → y' < c₂ →
        (τ - T x y) / (c₂ + (x - y)) ≤ (τ - T x y') / (c₂ + (x - y'))) := by
  unfold Equilibrium esa ict
  refine and_congr_right fun ⟨hx, hx', hy, hy'⟩ => and_congr ?_ ?_
  · refine forall_congr' fun x' => forall_congr' fun a => forall_congr' fun b => ?_
    rw [agency_eq (by linarith), agency_eq (by linarith), mul_le_mul_iff_right₀ h1, keep_le_iff]
  · refine forall_congr' fun y' => forall_congr' fun a => forall_congr' fun b => ?_
    rw [agency_eq (by linarith), agency_eq (by linarith), mul_le_mul_iff_right₀ h2, keep_le_iff]

/-! The relative attacks after net transfer `r`, before and after the tie point. -/

lemma before (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hx : 0 ≤ x) (hx' : x < c₁) (hy : 0 ≤ y) (hy' : y < c₂) (hr : x - y < rbar φ₁ φ₂ c₁ c₂) :
    T x y / (c₁ - (x - y)) = cold φ₁ φ₂ (c₁ - (x - y)) (c₂ + (x - y)) τ ∧
    (τ - T x y) / (c₂ + (x - y)) = hot φ₁ φ₂ (c₁ - (x - y)) (c₂ + (x - y)) τ :=
  (hT x y hx hx' hy hy').eq h1 h2 (by linarith) (by linarith) hτ
    ((hot_iff h1 h2 (by linarith) (by linarith)).mpr hr)

lemma after (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hx : 0 ≤ x) (hx' : x < c₁) (hy : 0 ≤ y) (hy' : y < c₂) (hr : rbar φ₁ φ₂ c₁ c₂ < x - y) :
    T x y / (c₁ - (x - y)) = hot φ₂ φ₁ (c₂ + (x - y)) (c₁ - (x - y)) τ ∧
    (τ - T x y) / (c₂ + (x - y)) = cold φ₂ φ₁ (c₂ + (x - y)) (c₁ - (x - y)) τ := by
  have h := (hT x y hx hx' hy hy').swap.eq h2 h1 (by linarith) (by linarith) hτ
    ((cold_iff h1 h2 (by linarith) (by linarith)).mpr hr)
  rw [sub_sub_cancel] at h
  exact ⟨h.2, h.1⟩

lemma at_tie (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ) (hT : Plays φ₁ φ₂ c₁ c₂ τ T)
    (hx : 0 ≤ x) (hx' : x < c₁) (hy : 0 ≤ y) (hy' : y < c₂) (hr : x - y = rbar φ₁ φ₂ c₁ c₂) :
    (cold φ₁ φ₂ (c₁ - (x - y)) (c₂ + (x - y)) τ ≤ T x y / (c₁ - (x - y)) ∧
      T x y / (c₁ - (x - y)) ≤ hot φ₂ φ₁ (c₂ + (x - y)) (c₁ - (x - y)) τ) ∧
    (cold φ₂ φ₁ (c₂ + (x - y)) (c₁ - (x - y)) τ ≤ (τ - T x y) / (c₂ + (x - y)) ∧
      (τ - T x y) / (c₂ + (x - y)) ≤ hot φ₁ φ₂ (c₁ - (x - y)) (c₂ + (x - y)) τ) := by
  have e := (tie_iff (φ₁ := φ₁) (φ₂ := φ₂) (c₁ := c₁) (c₂ := c₂) (r := x - y) h1 h2
    (by linarith) (by linarith)).mpr hr
  have h := hT x y hx hx' hy hy'
  exact ⟨h.tie_bounds h1 h2 (by linarith) (by linarith) hτ e,
    h.swap.tie_bounds h2 h1 (by linarith) (by linarith) hτ e.symm⟩

lemma cold_continuousAt (h3 : 0 < c₁ - r) :
    ContinuousAt (fun r => cold φ₁ φ₂ (c₁ - r) (c₂ + r) τ) r := by
  have hδ : ContinuousAt (fun r => δ φ₁ φ₂ (c₁ - r) (c₂ + r)) r := by
    unfold δ
    exact (Continuous.sqrt (by fun_prop)).continuousAt
  have hn : 0 ≤ δ φ₁ φ₂ (c₁ - r) (c₂ + r) := Real.sqrt_nonneg _
  unfold cold
  have a : ContinuousAt (fun r => (τ - δ φ₁ φ₂ (c₁ - r) (c₂ + r)) / (c₁ - r)) r :=
    (continuousAt_const.sub hδ).div (by fun_prop) h3.ne'
  have b : ContinuousAt (fun r => τ / (c₁ - r + δ φ₁ φ₂ (c₁ - r) (c₂ + r))) r :=
    continuousAt_const.div ((by fun_prop : ContinuousAt (fun r => c₁ - r) r).add hδ)
      (add_pos_of_pos_of_nonneg h3 hn).ne'
  exact Filter.Tendsto.max tendsto_const_nhds (Filter.Tendsto.min a b)

/-- Close to the tie point the attack on the donor is close to its value there. -/
lemma near_left {v R : ℝ} (h3 : 0 < c₁ - R)
    (hv : cold φ₁ φ₂ (c₁ - R) (c₂ + R) τ < v) :
    ∃ ε > 0, ∀ r, |r - R| < ε → cold φ₁ φ₂ (c₁ - r) (c₂ + r) τ < v := by
  have hc := cold_continuousAt (φ₁ := φ₁) (φ₂ := φ₂) (c₂ := c₂) (τ := τ) h3
  have := hc.eventually_lt_const hv
  rw [Metric.eventually_nhds_iff] at this
  obtain ⟨ε, hε, h⟩ := this
  exact ⟨ε, hε, fun r hr => h (by rwa [Real.dist_eq])⟩

/-- With both transfers positive, the tie point is not an equilibrium. -/
lemma not_both (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hE : Equilibrium φ₁ φ₂ c₁ c₂ τ T x y)
    (hx : 0 < x) (hy : 0 < y) (hr : x - y = rbar φ₁ φ₂ c₁ c₂) : False := by
  obtain ⟨⟨_, hx', _, hy'⟩, hV, hW⟩ := (equilibrium_iff h1 h2).mp hE
  have hR1 := rbar_lt h1 h2 hc1 hc2
  have hR2 := neg_lt_rbar h1 h2 hc1 hc2
  have d1 : 0 < c₁ - (x - y) := by linarith
  have d2 : 0 < c₂ + (x - y) := by linarith
  have e := (tie_iff (φ₁ := φ₁) (φ₂ := φ₂) h1 h2 d1 d2).mpr hr
  have hB := hT x y hx.le hx' hy.le hy'
  rcases lt_or_ge τ (c₁ + c₂) with hs | hs
  · rcases tie_gap h1 h2 d1 d2 hτ e (by linarith) hB with g | g
    · -- the ESA lowers `x` a little
      obtain ⟨ε, hε, hn⟩ := near_left d1 g
      have a0 : max 0 (x - ε / 2) < x := max_lt hx (by linarith)
      have a1 : x - ε / 2 ≤ max 0 (x - ε / 2) := le_max_right _ _
      have a2 : 0 ≤ max 0 (x - ε / 2) := le_max_left _ _
      set x' := max 0 (x - ε / 2)
      have l := hV x' a2 (by linarith)
      rw [(before h1 h2 hτ hT a2 (by linarith) hy.le hy' (by linarith)).1] at l
      have := hn (x' - y) (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · -- the ICT agency lowers `y` a little
      have d1' : 0 < c₂ - (y - x) := by linarith
      have d2' : 0 < c₁ + (y - x) := by linarith
      have g' : cold φ₂ φ₁ (c₂ - (y - x)) (c₁ + (y - x)) τ < (τ - T x y) / (c₂ + (x - y)) := by
        have e1 : c₂ - (y - x) = c₂ + (x - y) := by ring
        have e2 : c₁ + (y - x) = c₁ - (x - y) := by ring
        rw [e1, e2]; exact g
      obtain ⟨ε, hε, hn⟩ := near_left d1' g'
      have a0 : max 0 (y - ε / 2) < y := max_lt hy (by linarith)
      have a1 : y - ε / 2 ≤ max 0 (y - ε / 2) := le_max_right _ _
      have a2 : 0 ≤ max 0 (y - ε / 2) := le_max_left _ _
      set y' := max 0 (y - ε / 2)
      have l := hW y' a2 (by linarith)
      rw [(after h1 h2 hτ hT hx.le hx' a2 (by linarith) (by linarith)).2] at l
      have := hn (y' - x) (by rw [abs_lt]; constructor <;> linarith)
      have e1 : c₂ - (y' - x) = c₂ + (x - y') := by ring
      have e2 : c₁ + (y' - x) = c₁ - (x - y') := by ring
      rw [e1, e2] at this
      linarith
  · -- a strong TO: the ESA takes its whole transfer back
    have v := tie_strong_val h1 h2 d1 d2 hτ e (by linarith) hB
    have l := hV 0 le_rfl hc1
    rw [v, (before h1 h2 hτ hT le_rfl hc1 hy.le hy' (by linarith)).1] at l
    have := cold_lt_of_hot (φ₁ := φ₁) (φ₂ := φ₂) (d₁ := c₁ - (0 - y)) (d₂ := c₂ + (0 - y)) h1 h2
      (by linarith) (by linarith) hτ
      ((hot_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith))
    have e1 : c₁ - (x - y) + (c₂ + (x - y)) = c₁ + c₂ := by ring
    have e2 : c₁ - (0 - y) + (c₂ + (0 - y)) = c₁ + c₂ := by ring
    rw [e1] at l
    rw [e2] at this
    linarith

/-- Nobody transfers beyond the tie point. -/
lemma not_beyond (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ)
    (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hE : Equilibrium φ₁ φ₂ c₁ c₂ τ T x y) (hx : 0 < x) :
    x - y ≤ rbar φ₁ φ₂ c₁ c₂ := by
  obtain ⟨⟨_, hx', hy, hy'⟩, hV, _⟩ := (equilibrium_iff h1 h2).mp hE
  by_contra hc
  push Not at hc
  have a0 : max 0 (x - (x - y - rbar φ₁ φ₂ c₁ c₂) / 2) < x := max_lt hx (by linarith)
  have a1 := le_max_right 0 (x - (x - y - rbar φ₁ φ₂ c₁ c₂) / 2)
  have a2 := le_max_left 0 (x - (x - y - rbar φ₁ φ₂ c₁ c₂) / 2)
  set x' := max 0 (x - (x - y - rbar φ₁ φ₂ c₁ c₂) / 2)
  have l := hV x' a2 (by linarith)
  rw [(after h1 h2 hτ hT hx.le hx' hy hy' hc).1,
    (after h1 h2 hτ hT a2 (by linarith) hy hy' (by linarith)).1] at l
  have := hot_lt (d₁ := c₂ + (x - y)) (d₂ := c₁ - (x - y)) (e₁ := c₂ + (x' - y))
    (e₂ := c₁ - (x' - y)) h2 h1 (by linarith) (by linarith) hτ (by ring) (by linarith)
    ((cold_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith)).le
  linarith

/-- Before the tie point the receiver gives nothing back. -/
lemma not_back (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hτ : 0 < τ)
    (hT : Plays φ₁ φ₂ c₁ c₂ τ T) (hE : Equilibrium φ₁ φ₂ c₁ c₂ τ T x y) (hy : 0 < y) :
    rbar φ₁ φ₂ c₁ c₂ ≤ x - y := by
  obtain ⟨⟨hx, hx', _, hy'⟩, _, hW⟩ := (equilibrium_iff h1 h2).mp hE
  by_contra hc
  push Not at hc
  have a0 : max 0 (y - (rbar φ₁ φ₂ c₁ c₂ - (x - y)) / 2) < y := max_lt hy (by linarith)
  have a1 := le_max_right 0 (y - (rbar φ₁ φ₂ c₁ c₂ - (x - y)) / 2)
  have a2 := le_max_left 0 (y - (rbar φ₁ φ₂ c₁ c₂ - (x - y)) / 2)
  set y' := max 0 (y - (rbar φ₁ φ₂ c₁ c₂ - (x - y)) / 2)
  have l := hW y' a2 (by linarith)
  rw [(before h1 h2 hτ hT hx hx' hy.le hy' hc).2,
    (before h1 h2 hτ hT hx hx' a2 (by linarith) (by linarith)).2] at l
  have := hot_lt (d₁ := c₁ - (x - y)) (d₂ := c₂ + (x - y)) (e₁ := c₁ - (x - y'))
    (e₂ := c₂ + (x - y')) h1 h2 (by linarith) (by linarith) hτ (by ring) (by linarith)
    ((hot_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith)).le
  linarith

/-- **Steps 1-3.** The equilibria are the transfers of the ESA that minimize the attack on it. -/
theorem core (h1 : 0 < φ₁) (h2 : 0 < φ₂) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hτ : 0 < τ)
    (hκ : φ₁ / c₁ < φ₂ / c₂) (hT : Plays φ₁ φ₂ c₁ c₂ τ T) :
    Equilibrium φ₁ φ₂ c₁ c₂ τ T x y ↔
      y = 0 ∧ (0 ≤ x ∧ x ≤ rbar φ₁ φ₂ c₁ c₂ ∧
        ∀ x', 0 ≤ x' → x' ≤ rbar φ₁ φ₂ c₁ c₂ →
          cold φ₁ φ₂ (c₁ - x) (c₂ + x) τ ≤ cold φ₁ φ₂ (c₁ - x') (c₂ + x') τ) ∧
      T x 0 / (c₁ - x) = cold φ₁ φ₂ (c₁ - x) (c₂ + x) τ := by
  have hR0 := rbar_pos h1 h2 hc1 hc2 hκ
  have hR1 := rbar_lt h1 h2 hc1 hc2
  constructor
  · intro hE
    obtain ⟨⟨hx, hx', hy, hy'⟩, hV, hW⟩ := (equilibrium_iff h1 h2).mp hE
    have hy0 : y = 0 := by
      by_contra hne
      have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
      have b := not_back h1 h2 hτ hT hE hyp
      have hxp : 0 < x := by linarith
      exact not_both h1 h2 hc1 hc2 hτ hT hE hxp hyp
        (le_antisymm (not_beyond h1 h2 hτ hT hE hxp) b)
    subst hy0
    have hxR : x ≤ rbar φ₁ φ₂ c₁ c₂ := by
      rcases hx.lt_or_eq with hx0 | hx0
      · simpa using not_beyond h1 h2 hτ hT hE hx0
      · linarith
    have low : ∀ x', 0 ≤ x' → x' < rbar φ₁ φ₂ c₁ c₂ →
        T x 0 / (c₁ - x) ≤ cold φ₁ φ₂ (c₁ - x') (c₂ + x') τ := by
      intro x' a b
      have l := hV x' a (by linarith)
      rw [(before h1 h2 hτ hT a (by linarith) le_rfl hc2 (by linarith)).1] at l
      simpa using l
    have low' : ∀ x', 0 ≤ x' → x' ≤ rbar φ₁ φ₂ c₁ c₂ →
        T x 0 / (c₁ - x) ≤ cold φ₁ φ₂ (c₁ - x') (c₂ + x') τ := by
      intro x' a b
      rcases b.lt_or_eq with b | b
      · exact low x' a b
      · by_contra hcon
        push Not at hcon
        obtain ⟨ε, hε, hn⟩ := near_left (by linarith) hcon
        have a0 : max 0 (x' - ε / 2) < x' := max_lt (by linarith) (by linarith)
        have a1 := le_max_right 0 (x' - ε / 2)
        have a2 := le_max_left 0 (x' - ε / 2)
        set z := max 0 (x' - ε / 2)
        have := hn z (by rw [abs_lt]; constructor <;> linarith)
        linarith [low z a2 (by linarith)]
    have up : cold φ₁ φ₂ (c₁ - x) (c₂ + x) τ ≤ T x 0 / (c₁ - x) := by
      rcases hxR.lt_or_eq with b | b
      · have := (before h1 h2 hτ hT hx hx' le_rfl hc2 (by linarith)).1
        simp only [sub_zero] at this
        exact this.ge
      · have := (at_tie h1 h2 hτ hT hx hx' le_rfl hc2 (by linarith)).1.1
        simpa using this
    have eq := le_antisymm (low' x hx hxR) up
    exact ⟨rfl, ⟨hx, hxR, fun x' a b => eq ▸ low' x' a b⟩, eq⟩
  · rintro ⟨rfl, ⟨hx, hxR, hmin⟩, hV⟩
    have hx' : x < c₁ := by linarith
    rw [equilibrium_iff h1 h2]
    refine ⟨⟨hx, hx', le_rfl, hc2⟩, fun x' a b => ?_, fun y' a b => ?_⟩
    · simp only [sub_zero]
      rw [hV]
      rcases lt_trichotomy x' (rbar φ₁ φ₂ c₁ c₂) with c | c | c
      · have := (before h1 h2 hτ hT a b le_rfl hc2 (by linarith)).1
        simp only [sub_zero] at this
        rw [this]
        exact hmin x' a c.le
      · have := (at_tie h1 h2 hτ hT a b le_rfl hc2 (by linarith)).1.1
        simp only [sub_zero] at this
        exact (hmin x' a c.le).trans this
      · have t := (at_tie h1 h2 hτ hT hR0.le hR1 le_rfl hc2 (by linarith)).1
        have g := (after h1 h2 hτ hT a b le_rfl hc2 (by linarith)).1
        simp only [sub_zero] at t g
        rw [g]
        have m := hmin _ hR0.le le_rfl
        have := hot_lt (d₁ := c₂ + x') (d₂ := c₁ - x') (e₁ := c₂ + rbar φ₁ φ₂ c₁ c₂)
          (e₂ := c₁ - rbar φ₁ φ₂ c₁ c₂) h2 h1 (by linarith) (by linarith) hτ (by ring) (by linarith)
          ((tie_iff h1 h2 (by linarith) (by linarith)).mpr rfl).ge
        linarith [t.1, t.2]
    · rcases a.lt_or_eq with ay | ay
      · have w : (τ - T x 0) / (c₂ + (x - 0)) ≤ hot φ₁ φ₂ (c₁ - (x - 0)) (c₂ + (x - 0)) τ := by
          rcases hxR.lt_or_eq with b' | b'
          · exact (before h1 h2 hτ hT hx hx' le_rfl hc2 (by linarith)).2.le
          · exact (at_tie h1 h2 hτ hT hx hx' le_rfl hc2 (by linarith)).2.2
        rw [(before h1 h2 hτ hT hx hx' a b (by linarith)).2]
        refine w.trans (hot_lt h1 h2 (by linarith) (by linarith) hτ (by ring) (by linarith) ?_).le
        rcases hxR.lt_or_eq with b' | b'
        · exact ((hot_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith)).le
        · exact ((tie_iff h1 h2 (by linarith) (by linarith)).mpr (by linarith)).le
      · rw [← ay]

end core
end Scdg
