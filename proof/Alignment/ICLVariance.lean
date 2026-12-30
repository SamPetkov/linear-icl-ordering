import Alignment.ICL

/-! A direct bound on the test error difference. Work with the
reference point 1, which need not be an eigenvalue. -/

noncomputable section
namespace ICL

variable {n : ℕ} (μ : Law n) {κ s x z : ℝ}

theorem ratio_bounds (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) :
    0 < ratio μ κ s ∧ ratio μ κ s * s ≤ 23 / 15 := by
  obtain ⟨h0, hh, _, h1, h2⟩ := moments μ hs
  obtain ⟨hσ, _, hlu⟩ := scale_bounds μ hκ hs
  have hn := h0.trans hh
  have hk : 0 < κ := by linarith
  have he : 0 ≤ ε μ κ s := div_nonneg (by norm_num) hσ.le
  have ha : h μ s / κ ≤ 1/16 := (div_le_iff₀ hk).mpr (by linarith)
  have he' : ε μ κ s * s ≤ 8 / 15 := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
    unfold σ
    linarith only [mul_le_mul_of_nonneg_left ha hs.le]
  have ht' : ratio μ κ s ≤ h μ s + ε μ κ s := by
    unfold ratio v
    linarith only [mul_nonneg he hn]
  have hpos : 0 < h μ s :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) h1) (by positivity)
  exact ⟨hpos.trans_le hlu, by linarith only [mul_le_mul_of_nonneg_right ht' hs.le, h2, he']⟩

theorem linear_lower (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 2) :
    (343/11776) * ratio μ κ s * (x-z) ≤ K μ κ s x - K μ κ s z := by
  have hx0 := hz.trans hzx
  have hs' := s_lower μ hκ hs ht
  obtain ⟨ht0, hu⟩ := ratio_bounds μ hκ hs ht
  have hprod : (s+x)*(s+z) ≤ (8/7*s)*(8/7*s) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have bound : ratio μ κ s * ((s+x)*(s+z)) ≤ 23/15 * (64/49) * s := by
    apply le_trans (mul_le_mul_of_nonneg_left hprod ht0.le)
    linarith only [mul_le_mul_of_nonneg_right hu hs.le]
  have eq : (y s x - y s z) * ((s+x)*(s+z)) = (x-z)*s := by
    unfold y
    have hxp : 0 < s + x := by positivity
    have hzp : 0 < s + z := by positivity
    field_simp
    ring
  have hmain : (343/11776) * ratio μ κ s * (x-z) ≤ 7/120 * (y s x - y s z) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (s+x)*(s+z) by positivity)
    linarith only [eq, mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hzx)]
  refine hmain.trans ((slope_lower μ hκ hs ht hz hzx hx).trans ?_)
  have hv : v μ κ s ≤ 1 := by
    have hσ := (scale_bounds μ hκ hs).1
    exact sub_le_self _ (div_nonneg (by norm_num) hσ.le)
  exact mul_le_of_le_one_left (sub_nonneg.mpr
    ((strict_order μ hκ hs ht).monotoneOn ⟨hz, hzx.trans hx⟩ ⟨hx0, hx⟩ hzx)) hv


theorem pointwise_gap (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16)
    (hx : 0 ≤ x) (hx' : x ≤ 2) :
    343/5888 * ratio μ κ s * (x-1)^2 ≤ 2 * (x-1) * (K μ κ s x - K μ κ s 1) := by
  rcases le_total 1 x with hl | hr
  · have hb := linear_lower μ hκ hs ht (by norm_num : (0:ℝ) ≤ 1) hl hx'
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]
  · have hb := linear_lower μ hκ hs ht hx hr (by norm_num : (1:ℝ) ≤ 2)
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr)]

/-- The gap at reflected test covariance, in the deterministic trace formula. -/
theorem reflected_gap (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) :
    343/5888 * ratio μ κ s * (∑ i, μ.p i * (μ.x i - 1)^2) ≤
    ∑ i, μ.p i * ((μ.x i - (2 - μ.x i)) * K μ κ s (μ.x i)) := by
  have hc : ∑ i, (μ.p i * μ.x i - μ.p i) * (2 * K μ κ s 1) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, μ.mean, μ.mass, sub_self, zero_mul]
  rw [Finset.mul_sum, ← sub_zero (∑ i, μ.p i * ((μ.x i - (2 - μ.x i)) * K μ κ s (μ.x i))),
    ← hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (pointwise_gap μ hκ hs ht (μ.hx i) (μ.hx' i)) (μ.hp i)]

end ICL
