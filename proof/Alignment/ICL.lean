import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Spectral order in the deterministic linear-attention formula.
Fixed parameters: c = 1, α = 8, ρ = 3, δ = 1/2. -/

noncomputable section
namespace ICL

/-- A finite spectral law with support in [0,2] and mean one. -/
structure Law (n : ℕ) where
  x : Fin n → ℝ
  p : Fin n → ℝ
  hx : ∀ i, 0 ≤ x i
  hx' : ∀ i, x i ≤ 2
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
def ε (κ s : ℝ) : ℝ := (1/2) / σ μ κ s
def v (κ s : ℝ) : ℝ := 1 - ε μ κ s
def ratio (κ s : ℝ) : ℝ := 1 - v μ κ s * (1 - h μ s)
def den (κ s : ℝ) : ℝ :=
  (1/2) * (1 - h μ s) + (σ μ κ s - 1/2) * b μ κ s * θ μ s
def R (κ s : ℝ) : ℝ := (3 + (1/2) * (2 * h μ s - 1)) / den μ κ s
def K (κ s x : ℝ) : ℝ :=
  (1 - y s x) * (1 + ε μ κ s * R μ κ s + v μ κ s * b μ κ s * R μ κ s * y s x)
    / v μ κ s

variable {κ s x z : ℝ}

theorem y_bounds (hs : 0 < s) (hx : 0 ≤ x) : 0 ≤ y s x ∧ y s x < 1 := by
  unfold y
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < s + x)).mpr (by linarith)⟩

theorem y_lt (hs : 0 < s) (hz : 0 ≤ z) (hzx : z < x) : y s z < y s x := by
  have hx := hz.trans hzx.le
  unfold y
  exact (div_lt_div_iff₀ (by positivity : 0 < s + z) (by positivity : 0 < s + x)).mpr
    (by nlinarith only [mul_lt_mul_of_pos_left hzx hs])

theorem moments (hs : 0 < s) :
    0 ≤ h₂ μ s ∧ h₂ μ s ≤ h μ s ∧ h μ s < 1 ∧
    1 ≤ (s + 2) * h μ s ∧ s * h μ s ≤ 1 := by
  have eq (i : Fin n) : (s + μ.x i) * y s (μ.x i) = μ.x i := by
    have := μ.hx i
    unfold y
    exact mul_div_cancel₀ _ (by positivity : s + μ.x i ≠ 0)
  have hlo : 1 ≤ (s + 2) * h μ s := by
    unfold h
    rw [Finset.mul_sum, ← μ.mean]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (μ.hp i)
    exact (eq i).symm.le.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (μ.hx' i) s) (y_bounds hs (μ.hx i)).1)
  have hhi : s * h μ s ≤ 1 := by
    unfold h
    rw [Finset.mul_sum, ← μ.mean]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (μ.hp i)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (μ.hx i))
      (y_bounds hs (μ.hx i)).1).trans_eq (eq i)
  have hu : h μ s < 1 := by
    have hu' : (s+2) * h μ s ≤ 2 := by
      unfold h
      rw [Finset.mul_sum]
      apply le_trans (b := ∑ i, μ.p i * 2) _ (by rw [← Finset.sum_mul, μ.mass, one_mul])
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (μ.hp i)
      unfold y
      rw [← mul_div_assoc, div_le_iff₀ (add_pos_of_pos_of_nonneg hs (μ.hx i))]
      nlinarith only [mul_le_mul_of_nonneg_left (μ.hx' i) hs.le]
    exact lt_of_mul_lt_mul_left (by linarith : (s+2) * h μ s < (s+2) * 1) (by positivity)
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp i) (sq_nonneg _), ?_, hu, hlo, hhi⟩
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ.hp i)
  obtain ⟨hy, hy'⟩ := y_bounds hs (μ.hx i)
  rw [pow_two]
  exact mul_le_of_le_one_right hy hy'.le


theorem scale_bounds (hκ : 1 ≤ κ) (hs : 0 < s) :
    0 < σ μ κ s ∧ σ μ κ s ≤ s ∧ h μ s ≤ ratio μ κ s := by
  obtain ⟨h0, hh, hu, _, _⟩ := moments μ hs
  have hk : 0 < κ := by linarith
  have ha := (div_lt_one hk).mpr (hu.trans_le hκ)
  have hd := div_nonneg (h0.trans hh) hk.le
  have hσ : 0 < σ μ κ s := mul_pos hs (sub_pos.mpr ha)
  have he : 0 ≤ ε μ κ s := div_nonneg (by norm_num) hσ.le
  refine ⟨hσ, mul_le_of_le_one_right hs.le (by linarith), ?_⟩
  unfold ratio v
  nlinarith only [mul_nonneg he (sub_nonneg.mpr hu.le)]

theorem s_lower (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) :
    14 ≤ s := by
  have h := (scale_bounds μ hκ hs).2.2.trans ht
  have h' := (moments μ hs).2.2.2.1
  linarith only [h', mul_le_mul_of_nonneg_left h (show 0 ≤ s+2 by positivity)]

theorem sigma_lower (hκ : 1 ≤ κ) (hs : 14 ≤ s) : s / 2 ≤ σ μ κ s ∧ 1/2 < σ μ κ s := by
  have hsp : 0 < s := by linarith
  have hk : 0 < κ := by linarith
  obtain ⟨h0, hh, _, _, h1⟩ := moments μ hsp
  have hm : h μ s ≤ 1/2 := by nlinarith only [h1, mul_le_mul_of_nonneg_right hs (h0.trans hh)]
  have hd : h μ s / κ ≤ 1/2 := (div_le_iff₀ hk).mpr (by linarith)
  have hlow : s / 2 ≤ σ μ κ s := by
    unfold σ
    nlinarith only [mul_le_mul_of_nonneg_left hd hsp.le]
  exact ⟨hlow, by linarith⟩

theorem bounds (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) :
    15/16 ≤ b μ κ s ∧ b μ κ s ≤ 1 ∧ ε μ κ s ≤ 1/25 ∧
    0 < den μ κ s ∧ 5/3 ≤ R μ κ s := by
  obtain ⟨h0, hh, _, _, h1⟩ := moments μ hs
  obtain ⟨hp, hσ, ht'⟩ := scale_bounds μ hκ hs
  have hs' := s_lower μ hκ hs ht
  have hu := ht'.trans ht
  have hk : 0 < κ := by linarith
  have hd : 0 < κ - h₂ μ s := by linarith
  have hb : 15/16 ≤ b μ κ s := (le_div_iff₀ hd).mpr (by linarith)
  have hb' : b μ κ s ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : ε μ κ s ≤ 1/25 := by
    have hc : h μ s / κ ≤ 1/16 := (div_le_iff₀ hk).mpr (by linarith)
    have hv := mul_le_mul hs' (show (15:ℝ)/16 ≤ 1 - h μ s / κ by linarith)
      (by norm_num) hs.le
    apply (div_le_iff₀ hp).mpr
    unfold σ
    linarith only [hv]
  have htpos := sub_pos.mpr (sigma_lower μ hκ hs').2
  have hθ : 0 ≤ θ μ s := sub_nonneg.mpr hh
  have hb0 : 0 ≤ b μ κ s := by linarith
  have hδ : 0 < (1/2) * (1 - h μ s) := by linarith
  have hden : 0 < den μ κ s :=
    add_pos_of_pos_of_nonneg hδ (mul_nonneg (mul_nonneg htpos.le hb0) hθ)
  have hterm : (σ μ κ s - 1/2) * b μ κ s * θ μ s ≤ 1 := by
    apply le_trans _ h1
    apply mul_le_mul _ (show θ μ s ≤ h μ s by unfold θ; linarith) hθ hs.le
    exact (mul_le_of_le_one_right htpos.le hb').trans (by linarith)
  refine ⟨hb, hb', he, hden, (le_div_iff₀ hden).mpr ?_⟩
  unfold den
  linarith only [hterm, h0, hh]

theorem y_eighth (hs : 14 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    y s x ≤ 1/8 := by
  apply (div_le_iff₀ (show 0 < s + x by linarith)).mpr
  linarith

theorem slope_lower (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 2) :
    (7/120) * (y s x - y s z) ≤ v μ κ s * (K μ κ s x - K μ κ s z) := by
  obtain ⟨hb, _, he, _, hR⟩ := bounds μ hκ hs ht
  have hs' := s_lower μ hκ hs ht
  have hv : 24/25 ≤ v μ κ s := by unfold v; linarith
  have hvp : 0 < v μ κ s := by linarith
  have hx' := y_eighth hs' (hz.trans hzx) hx
  have hz' := y_eighth hs' hz (hzx.trans hx)
  have hy : 0 ≤ y s x - y s z := by
    rcases hzx.eq_or_lt with heq | hlt
    · simpa only [heq, sub_self] using le_refl (0:ℝ)
    · exact (sub_pos.mpr (y_lt hs hz hlt)).le
  have hprod := mul_le_mul hv hb (by norm_num) hvp.le
  have hsum : 3/4 ≤ 1 - y s x - y s z := by linarith only [hx', hz']
  have hinner : 127/200 ≤ v μ κ s * b μ κ s * (1 - y s x - y s z) - ε μ κ s := by
    have hh := mul_le_mul hprod hsum (by norm_num) ((by norm_num : (0:ℝ) ≤ 24/25 * (15/16)).trans hprod)
    linarith only [hh, he]
  have hmain := mul_le_mul hinner hR (by norm_num) ((by norm_num : (0:ℝ) ≤ 127/200).trans hinner)
  apply le_trans (b := ((v μ κ s * b μ κ s * (1 - y s x - y s z) - ε μ κ s) *
    R μ κ s - 1) * (y s x - y s z)) (mul_le_mul_of_nonneg_right (by linarith only [hmain]) hy)
  apply le_of_eq
  unfold K
  rw [mul_sub (v μ κ s) (_ / _) (_ / _), mul_div_cancel₀ _ hvp.ne', mul_div_cancel₀ _ hvp.ne']
  ring

theorem strict_order (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) :
    StrictMonoOn (K μ κ s) (Set.Icc (0:ℝ) 2) := by
  intro z hz x hx hzx
  have hv : 0 < v μ κ s := by
    unfold v
    linarith only [(bounds μ hκ hs ht).2.2.1]
  have hy := sub_pos.mpr (y_lt hs hz.1 hzx)
  have hlt := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 7/120) hy)
    (slope_lower μ hκ hs ht hz.1 hzx.le hx.2)
  exact sub_pos.mp (pos_of_mul_pos_right hlt hv.le)

/-- The lower bound, including strict positivity, for every admissible scale. -/
theorem finite_ratio (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16)
    (hz : 0 ≤ z) (hzx : z < x) (hx : x ≤ 2) :
    0 < (7/120) * (y s x - y s z) ∧
    (7/120) * (y s x - y s z) ≤ v μ κ s * (K μ κ s x - K μ κ s z) :=
  ⟨mul_pos (by norm_num) (sub_pos.mpr (y_lt hs hz hzx)), slope_lower μ hκ hs ht hz hzx.le hx⟩

end ICL
