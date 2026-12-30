import Alignment.ICLVariance
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid

/-! Existence and uniqueness of the normalized scale for the finite-ratio result. -/
noncomputable section
namespace ICL

variable {n : ℕ} (μ : Law n) {κ τ s t : ℝ}

theorem ratio_continuous (hκ : 1 ≤ κ) {r : ℝ} :
    ContinuousOn (ratio μ κ) (Set.Icc 14 r) := by
  have hh : ContinuousOn (h μ) (Set.Icc 14 r) := by
    unfold h
    apply continuousOn_finsetSum
    intro i _
    have hi : ContinuousOn (fun s : ℝ => μ.x i / (s + μ.x i)) (Set.Icc 14 r) := by
      refine continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_
      intro x hx
      change x + μ.x i ≠ 0
      linarith only [hx.1, μ.hx i]
    exact continuousOn_const.mul hi
  have hc : ContinuousOn (σ μ κ) (Set.Icc 14 r) :=
    continuousOn_id.mul (continuousOn_const.sub (hh.div_const κ))
  have he : ContinuousOn (ε μ κ) (Set.Icc 14 r) :=
    continuousOn_const.div hc (fun s hs => (scale_bounds μ hκ (by linarith only [hs.1] : 0 < s)).1.ne')
  exact continuousOn_const.sub ((continuousOn_const.sub he).mul (continuousOn_const.sub hh))

theorem ratio_anti (hκ : 1 ≤ κ) (hs : 14 ≤ s) (hst : s < t) :
    ratio μ κ t < ratio μ κ s := by
  have hs0 : 0 < s := by linarith
  have hk : 0 < κ := by linarith
  have hh : h μ t ≤ h μ s := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ.hp i)
    exact div_le_div_of_nonneg_left (μ.hx i) (add_pos_of_pos_of_nonneg hs0 (μ.hx i))
      (add_le_add_left hst.le _)
  have h1 := (moments μ hs0).2.2.1
  have hσ : σ μ κ s < σ μ κ t := by
    have ha := sub_pos.mpr ((div_lt_one hk).mpr (h1.trans_le hκ))
    exact (mul_lt_mul_of_pos_right hst ha).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hh hk.le) 1)
        (hs0.trans hst).le)
  have hl := (sigma_lower μ hκ hs).2
  have hp := (scale_bounds μ hκ hs0).1
  have hv : 0 < v μ κ s := sub_pos.mpr ((div_lt_one hp).mpr hl)
  have hv' : v μ κ s < v μ κ t :=
    sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) hp hσ) 1
  apply sub_lt_sub_left
  exact (mul_lt_mul_of_pos_right hv' (sub_pos.mpr h1)).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) (hv.trans hv').le)

theorem ratio_small (hκ : 1 ≤ κ) (hs : 14 ≤ s) : ratio μ κ s ≤ 2/s := by
  have hs0 : 0 < s := by linarith
  obtain ⟨h0, hh, _, _, h1⟩ := moments μ hs0
  have hσ := (scale_bounds μ hκ hs0).1
  have he : 0 ≤ ε μ κ s := div_nonneg (by norm_num) hσ.le
  have he' : ε μ κ s * s ≤ 1 := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
    linarith only [(sigma_lower μ hκ hs).1]
  have hu : ratio μ κ s ≤ h μ s + ε μ κ s := by
    unfold ratio v
    linarith only [mul_nonneg he (h0.trans hh)]
  exact (le_div_iff₀ hs0).mpr (by linarith only [mul_le_mul_of_nonneg_right hu hs0.le, h1, he'])

theorem unique_scale (hκ : 1 ≤ κ) (hτ : 0 < τ) (hτ' : τ ≤ 1/16) :
    ∃! s : ℝ, 0 < s ∧ ratio μ κ s = τ := by
  have hends : 14 ≤ 2/τ := (le_div_iff₀ hτ).mpr (by linarith)
  have hlow : τ ≤ ratio μ κ 14 := by
    have hh := (scale_bounds μ hκ (show (0:ℝ) < 14 by norm_num)).2.2
    have hm := (moments μ (show (0:ℝ) < 14 by norm_num)).2.2.2.1
    linarith only [hm, hh, hτ']
  have hhigh : ratio μ κ (2/τ) ≤ τ := by
    apply le_trans (ratio_small μ hκ hends)
    rw [div_div_eq_mul_div]
    linarith
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hends (ratio_continuous μ hκ) ⟨hhigh, hlow⟩
  refine ⟨s, ⟨by linarith only [hs.1], he⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  have ht14 := s_lower μ hκ ht (ht'.le.trans hτ')
  rcases lt_trichotomy t s with hlt | heq | hgt
  · exact False.elim ((ratio_anti μ hκ ht14 hlt).ne (he.trans ht'.symm))
  · exact heq
  · exact False.elim ((ratio_anti μ hκ hs.1 hgt).ne (ht'.trans he.symm))

/-- There is a unique scale at each allowed ratio. At this scale, the
ordering is strict on the entire interval, and the reflected gap dominates
the spectral variance with a coefficient independent of dimension. -/
theorem reversal (hκ : 1 ≤ κ) (hτ : 0 < τ) (hτ' : τ ≤ 1/16) :
    ∃! s : ℝ, 0 < s ∧ ratio μ κ s = τ ∧
      StrictMonoOn (K μ κ s) (Set.Icc (0:ℝ) 2) ∧
      (∀ x z : ℝ, 0 ≤ z → z < x → x ≤ 2 →
        0 < (7/120) * (y s x - y s z) ∧
        (7/120) * (y s x - y s z) ≤ v μ κ s * (K μ κ s x - K μ κ s z)) ∧
      343/5888 * τ * (∑ i, μ.p i * (μ.x i - 1)^2) ≤
        ∑ i, μ.p i * ((μ.x i - (2 - μ.x i)) * K μ κ s (μ.x i)) := by
  obtain ⟨s, ⟨hs, he⟩, hu⟩ := unique_scale μ hκ hτ hτ'
  have ht := he.le.trans hτ'
  exact ⟨s, ⟨hs, he, strict_order μ hκ hs ht,
    fun _ _ hz hzx hx => finite_ratio μ hκ hs ht hz hzx hx,
    he ▸ reflected_gap μ hκ hs ht⟩, fun t h => hu t ⟨h.1, h.2.1⟩⟩

end ICL
