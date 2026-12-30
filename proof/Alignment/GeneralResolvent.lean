import Alignment.ShortScale
import Mathlib.Algebra.BigOperators.Field

/-! The deterministic resolvent for arbitrary positive task and context ratios.
The auxiliary parameter d denotes the context noise δ. The physical noise
variance is ρ. All spectral averages are with respect to the same finite law. -/
noncomputable section
namespace ICLShort

variable {n : ℕ} (μ : Law n) {κ α ρ d s x z τ : ℝ}

def v (κ s d : ℝ) : ℝ := 1 - ε μ κ s d
def tEff (κ s d : ℝ) : ℝ := σ μ κ s - d
def M (κ s : ℝ) : ℝ := (1 - h μ s) / σ μ κ s
def M' (κ s : ℝ) : ℝ := (b μ κ s * θ μ s - (1 - h μ s)) / σ μ κ s ^ 2
def F (κ s x : ℝ) : ℝ := 1 / ((1 - h μ s / κ) * x + σ μ κ s)
def F' (κ s x : ℝ) : ℝ := (1 - y s x) * (b μ κ s * y s x - 1) / σ μ κ s ^ 2

def qnum (κ s d ρ : ℝ) : ℝ :=
  ρ + σ μ κ s - σ μ κ s ^ 2 * M μ κ s -
    tEff μ κ s d * (1 - 2 * σ μ κ s * M μ κ s - σ μ κ s ^ 2 * M' μ κ s)
def qden (κ s d τ : ℝ) : ℝ :=
  τ - (1 - 2 * tEff μ κ s d * M μ κ s - tEff μ κ s d ^ 2 * M' μ κ s)
def q (κ s d ρ τ : ℝ) : ℝ := qnum μ κ s d ρ / qden μ κ s d τ
def cost (κ s d ρ τ x : ℝ) : ℝ :=
  q μ κ s d ρ τ * F μ κ s x +
    (q μ κ s d ρ τ * tEff μ κ s d - σ μ κ s ^ 2) * F' μ κ s x

theorem F_eq (hs : 0 < s) (hx : 0 ≤ x) :
    F μ κ s x = (1 - y s x) / σ μ κ s := by
  have hxp := add_pos_of_pos_of_nonneg hs hx
  have hy : 1 - y s x = s / (s + x) := by
    unfold y
    field_simp
    ring
  unfold F σ
  by_cases ha : 1 - h μ s / κ = 0
  · rw [ha, zero_mul, mul_zero, add_zero, div_zero, div_zero]
  have hm : (1 - h μ s / κ) * x + s * (1 - h μ s / κ) ≠ 0 := by
    rw [mul_comm _ x, ← add_mul, add_comm x s]
    exact mul_ne_zero hxp.ne' ha
  rw [hy, div_eq_div_iff hm (mul_ne_zero hs.ne' ha), div_mul_eq_mul_div, eq_div_iff hxp.ne']
  ring

theorem M_eq (hs : 0 < s) :
    M μ κ s = ∑ i, μ.p i * F μ κ s (μ.x i) := by
  simp_rw [fun i => F_eq μ (κ := κ) hs (μ.hx i), ← mul_div_assoc]
  rw [← Finset.sum_div]
  unfold M h
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, μ.mass]

theorem M'_eq : M' μ κ s = ∑ i, μ.p i * F' μ κ s (μ.x i) := by
  unfold M' F'
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  unfold θ
  rw [show (1:ℝ) - h μ s = ∑ i, (μ.p i - μ.p i * y s (μ.x i)) by
    rw [Finset.sum_sub_distrib, μ.mass]; rfl]
  unfold h h₂
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem v_pos (hd : 0 < d) (hp : d < σ μ κ s) : 0 < v μ κ s d :=
  sub_pos.mpr ((div_lt_one (hd.trans hp)).mpr hp)

theorem den_pos (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s) :
    0 < den μ κ s d := by
  obtain ⟨_, hh, h1, _⟩ := moments μ hs
  obtain ⟨ha, hb, _⟩ := b_bounds μ hκ hs (below_kappa μ hκ hs (hd.trans hp))
  exact add_pos_of_pos_of_nonneg (mul_pos hd (sub_pos.mpr h1))
    (mul_nonneg (mul_pos (sub_pos.mpr hp) (ha.trans_le hb)).le (sub_nonneg.mpr hh))

theorem qnum_eq (hp : 0 < σ μ κ s) :
    qnum μ κ s d ρ = ρ + d * h μ s + tEff μ κ s d * b μ κ s * θ μ s := by
  unfold qnum tEff M M'
  field_simp
  ring

theorem qden_eq (hp : 0 < σ μ κ s) (he : ratio μ κ s d = τ) :
    qden μ κ s d τ = v μ κ s d * den μ κ s d / σ μ κ s := by
  rw [← he]
  unfold qden ratio tEff v ε den M M'
  field_simp
  ring

theorem qden_pos (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) : 0 < qden μ κ s d τ := by
  rw [qden_eq μ (hd.trans hp) he]
  exact div_pos (mul_pos (v_pos μ hd hp) (den_pos μ hκ hs hd hp)) (hd.trans hp)

theorem R_eq (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) :
    R μ κ s d ρ = v μ κ s d * q μ κ s d ρ τ / σ μ κ s - 1 := by
  have hp' := hd.trans hp
  have hv := v_pos μ hd hp
  have hD := den_pos μ hκ hs hd hp
  unfold R q
  rw [qnum_eq μ hp', qden_eq μ hp' he]
  field_simp
  unfold den tEff
  ring

theorem cost_eq (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) (hx : 0 ≤ x) :
    cost μ κ s d ρ τ x = K μ κ s d ρ x := by
  have hp' := hd.trans hp
  have hv : 0 < 1 - ε μ κ s d := v_pos μ hd hp
  unfold cost K F'
  rw [R_eq μ hκ hs hd hp he, F_eq μ hs hx]
  unfold v
  field_simp
  unfold ε tEff
  field_simp
  ring

theorem pair_difference (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    v μ κ s d * (cost μ κ s d ρ τ x - cost μ κ s d ρ τ z) =
      (y s x - y s z) * (R μ κ s d ρ *
        (v μ κ s d * b μ κ s * (1 - y s x - y s z) - ε μ κ s d) - 1) := by
  have hv : 0 < 1 - ε μ κ s d := v_pos μ hd hp
  rw [cost_eq μ hκ hs hd hp he hx, cost_eq μ hκ hs hd hp he hz]
  unfold K v
  rw [mul_sub, mul_div_cancel₀ _ hv.ne', mul_div_cancel₀ _ hv.ne']
  ring

end ICLShort
