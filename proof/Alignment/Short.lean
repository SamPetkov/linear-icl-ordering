import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Spectral order in the deterministic linear-attention formula.
Short contexts: c = 1, 0 < α ≤ 2 and ρ ≥ 0. -/

noncomputable section
namespace ICLShort

/-- A finite spectral law with nonnegative support and mean one. -/
structure Law (n : ℕ) where
  x : Fin n → ℝ
  p : Fin n → ℝ
  hx : ∀ i, 0 ≤ x i
  hp : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  mean : ∑ i, p i * x i = 1

variable {n : ℕ} (μ : Law n)

def y (s x : ℝ) : ℝ := x / (s + x)
def h (s : ℝ) : ℝ := ∑ i, μ.p i * y s (μ.x i)
def h₂ (s : ℝ) : ℝ := ∑ i, μ.p i * y s (μ.x i) ^ 2
def θ (s : ℝ) : ℝ := h μ s - h₂ μ s
def σ (κ s : ℝ) : ℝ := s * (1 - h μ s / κ)
def b (κ s : ℝ) : ℝ := (κ - h μ s) / (κ - h₂ μ s)
def δ (α ρ : ℝ) : ℝ := (1+ρ) / α
def ε (κ s d : ℝ) : ℝ := d / σ μ κ s
def ratio (κ s d : ℝ) : ℝ := 1 - (1 - ε μ κ s d) * (1 - h μ s)
def den (κ s d : ℝ) : ℝ :=
  d * (1 - h μ s) + (σ μ κ s - d) * b μ κ s * θ μ s
def R (κ s d ρ : ℝ) : ℝ := (ρ + d * (2 * h μ s - 1)) / den μ κ s d
def K (κ s d ρ x : ℝ) : ℝ :=
  (1 - y s x) * (1 + ε μ κ s d * R μ κ s d ρ +
    (1 - ε μ κ s d) * b μ κ s * R μ κ s d ρ * y s x) / (1 - ε μ κ s d)

variable {κ s x z d ρ α : ℝ}


theorem y_bounds (hs : 0 < s) (hx : 0 ≤ x) : 0 ≤ y s x ∧ y s x < 1 := by
  unfold y
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < s + x)).mpr (by linarith)⟩

theorem y_lt (hs : 0 < s) (hz : 0 ≤ z) (hzx : z < x) : y s z < y s x := by
  have hx := hz.trans hzx.le
  unfold y
  exact (div_lt_div_iff₀ (by positivity : 0 < s + z) (by positivity : 0 < s + x)).mpr
    (by nlinarith only [mul_lt_mul_of_pos_left hzx hs])

theorem moments (hs : 0 < s) :
    0 ≤ h₂ μ s ∧ h₂ μ s ≤ h μ s ∧ h μ s < 1 ∧ s * h μ s ≤ 1 := by
  have hh : h μ s < 1 := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < μ.p i := by
      by_contra hn
      have hsum : ∑ i, μ.p i ≤ 0 :=
        Finset.sum_nonpos fun i _ => le_of_not_gt fun h' => hn ⟨i, h'⟩
      linarith only [hsum, μ.mass]
    unfold h
    rw [← μ.mass]
    refine Finset.sum_lt_sum (fun j _ => mul_le_of_le_one_right (μ.hp j)
      (y_bounds hs (μ.hx j)).2.le) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_lt_of_lt_one_right hi (y_bounds hs (μ.hx i)).2
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp i) (sq_nonneg _), ?_, hh, ?_⟩
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ.hp i)
    obtain ⟨hy, hy'⟩ := y_bounds hs (μ.hx i)
    rw [pow_two]
    exact mul_le_of_le_one_right hy hy'.le
  · unfold h
    rw [Finset.mul_sum, ← μ.mean]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (μ.hp i)
    have hxp := add_pos_of_pos_of_nonneg hs (μ.hx i)
    unfold y
    rw [← mul_div_assoc, div_le_iff₀ hxp]
    nlinarith only [sq_nonneg (μ.x i)]

/-- Cauchy's inequality with equality remainder written as a weighted variance. -/
theorem cauchy (hs : 0 < s) : s * h μ s ^ 2 ≤ θ μ s := by
  let a := h μ s
  have hh : (2*s*a) * h μ s - s*a^2 * (∑ i, μ.p i * μ.x i) ≤ h μ s - h₂ μ s := by
    unfold h h₂
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hxp := add_pos_of_pos_of_nonneg hs (μ.hx i)
    have hsq := mul_nonneg (mul_nonneg (mul_nonneg (μ.hp i) hs.le) (μ.hx i))
      (sq_nonneg (1 - a * (s + μ.x i)))
    unfold y
    field_simp
    linarith only [hsq]
  rw [μ.mean] at hh
  unfold θ
  dsimp [a] at hh
  linarith only [hh]

theorem b_bounds (hκ : 0 < κ) (hs : 0 < s) (ha : h μ s < κ) :
    0 < 1 - h μ s / κ ∧ 1 - h μ s / κ ≤ b μ κ s ∧ b μ κ s ≤ 1 := by
  obtain ⟨h0, hh, _, _⟩ := moments μ hs
  have hp := sub_pos.mpr (hh.trans_lt ha)
  refine ⟨sub_pos.mpr ((div_lt_one hκ).mpr ha), ?_, (div_le_iff₀ hp).mpr (by linarith)⟩
  rw [show 1 - h μ s / κ = (κ - h μ s) / κ by rw [sub_div, div_self hκ.ne']]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr ha.le) hp (by linarith)

theorem lower (hκ : 0 < κ) (hs : 0 < s) (ha : h μ s < κ) (hd : d < σ μ κ s) :
    (1 - ε μ κ s d) * (σ μ κ s * h μ s)^2 ≤ (σ μ κ s - d) * b μ κ s * θ μ s := by
  obtain ⟨ha', hb, _⟩ := b_bounds μ hκ hs ha
  have hσ : 0 < σ μ κ s := mul_pos hs ha'
  have ht := sub_pos.mpr hd
  have hmain := mul_le_mul hb (cauchy μ hs) (mul_nonneg hs.le (sq_nonneg _)) (ha'.le.trans hb)
  calc
    _ = (σ μ κ s - d) * ((1 - h μ s / κ) * (s * h μ s ^ 2)) := by
      unfold ε
      field_simp
      unfold σ
      field_simp
    _ ≤ _ := by rw [mul_assoc (σ μ κ s - d)]; exact mul_le_mul_of_nonneg_left hmain ht.le

/-- Scalar step of the obstruction. The final square is in w = σh. -/
theorem obstruction {e w m u B : ℝ} (hd : (1+ρ)/2 ≤ d) (hρ : 0 ≤ ρ)
    (he : 0 < e) (he' : e < 1) (hw : 0 ≤ w) (hm : d*m = e*w)
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hu : (1-e)*w^2 ≤ u)
    (hl : -1 < B) (hb : B ≤ 1 - 2*e) :
    B * ((ρ + d * (2*m-1)) / (d * (1-m) + u)) < 1 := by
  have hd0 : 0 < d := by linarith
  have hu0 : 0 ≤ u := (mul_nonneg (sub_nonneg.mpr he'.le) (sq_nonneg _)).trans hu
  have hD := add_pos_of_pos_of_nonneg (mul_pos hd0 (sub_pos.mpr hm1)) hu0
  rw [← mul_div_assoc, div_lt_iff₀ hD, one_mul]
  rcases le_or_gt (ρ + d * (2*m-1)) 0 with hn | hn
  · rcases hn.eq_or_lt with heq | hlt
    · rw [heq, mul_zero]; exact hD
    have hn' := mul_lt_mul_of_neg_right hl hlt
    have hu' : 0 ≤ ρ + d*m + u :=
      add_nonneg (add_nonneg hρ (mul_nonneg hd0.le hm0)) hu0
    linarith only [hn', hu']
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb hn.le)
    rcases le_or_gt (1/2) e with hl' | hl'
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn.le) hD
    have hbound := mul_le_mul_of_nonneg_left (show ρ ≤ 2*d-1 by linarith)
      (show 0 ≤ 1-2*e by linarith)
    have hhalf := mul_le_mul_of_nonneg_left (show 1/2 ≤ d by linarith) he.le
    have hsquare := mul_nonneg (sub_nonneg.mpr he'.le) (sq_nonneg (2*w-3*e))
    have hw' := mul_nonneg (sq_nonneg e) hw
    have hs' := mul_nonneg he.le (sq_nonneg (2*e-1))
    have hm' := congrArg (fun r : ℝ => e*r) hm
    linarith only [hbound, hhalf, hsquare, hw', hs', hm, hm', hu, hl']

theorem short_order (hκ : 0 < κ) (hs : 0 < s) (ha : h μ s < κ)
    (hρ : 0 ≤ ρ) (hd : (1+ρ)/2 ≤ d) (hd' : d < σ μ κ s) :
    StrictAntiOn (K μ κ s d ρ) (Set.Ici (0:ℝ)) := by
  intro z hz x hx hzx
  have hd0 : 0 < d := by linarith
  have hp := hd0.trans hd'
  have he : 0 < ε μ κ s d := div_pos hd0 hp
  have he' : ε μ κ s d < 1 := (div_lt_one hp).mpr hd'
  have hv := sub_pos.mpr he'
  have hbx := y_bounds hs (show 0 ≤ x from hx)
  have hbz := y_bounds hs (show 0 ≤ z from hz)
  obtain ⟨hb0, hb, hb'⟩ := b_bounds μ hκ hs ha
  have hbpos := hb0.trans_le hb
  obtain ⟨h0, hh, hu, _⟩ := moments μ hs
  have hnm := h0.trans hh
  have hl : -1 < (1 - ε μ κ s d) * b μ κ s * (1 - y s x - y s z) - ε μ κ s d := by
    have hu' := mul_lt_mul_of_pos_left
      (show -1 < 1 - y s x - y s z by linarith only [hbx.2, hbz.2]) (mul_pos hv hbpos)
    linarith only [hu', mul_le_of_le_one_right hv.le hb']
  have hb'' : (1 - ε μ κ s d) * b μ κ s * (1 - y s x - y s z) - ε μ κ s d ≤
      1 - 2*ε μ κ s d := by
    have hu' := mul_le_of_le_one_right (mul_pos hv hbpos).le
      (show 1 - y s x - y s z ≤ 1 by linarith only [hbx.1, hbz.1])
    linarith only [hu', mul_le_of_le_one_right hv.le hb']
  have heq : d * h μ s = ε μ κ s d * (σ μ κ s * h μ s) := by
    unfold ε
    field_simp
  have hcheck := obstruction hd hρ he he' (mul_nonneg hp.le hnm) heq hnm hu
    (lower μ hκ hs ha hd') hl hb''
  change ((1 - ε μ κ s d) * b μ κ s * (1 - y s x - y s z) - ε μ κ s d) *
      R μ κ s d ρ < 1 at hcheck
  have hmain := mul_lt_mul_of_pos_right hcheck (sub_pos.mpr (y_lt hs hz hzx))
  unfold K
  apply (div_lt_div_iff_of_pos_right hv).mpr
  linarith only [hmain]

theorem short_context (hκ : 0 < κ) (hα : 0 < α) (hα' : α ≤ 2) (hρ : 0 ≤ ρ)
    (hs : 0 < s) (ha : h μ s < κ) (hd' : δ α ρ < σ μ κ s) :
    StrictAntiOn (K μ κ s (δ α ρ) ρ) (Set.Ici (0:ℝ)) :=
  short_order μ hκ hs ha hρ (div_le_div_of_nonneg_left (by linarith) hα hα') hd'

end ICLShort
