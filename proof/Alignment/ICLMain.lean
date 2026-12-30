import Alignment.ICLDerivatives
import Alignment.ICLScale

/-! The finite-ratio result with the original resolvent expression for cost. -/
noncomputable section
namespace ICL

variable {n : ℕ} (μ : Law n) {κ τ : ℝ}

def cost (κ s x : ℝ) : ℝ :=
  q μ κ s * F μ κ s x + (q μ κ s * t μ κ s - σ μ κ s ^ 2) * F' μ κ s x

/-- Fixed point, resolvent derivatives in the s parametrization, the exact
directional bound, and the difference in the two normalized trace terms. -/
theorem finite_spectrum (hκ : 1 ≤ κ) (hτ : 0 < τ) (hτ' : τ ≤ 1/16) :
    ∃! s : ℝ, 0 < s ∧ ratio μ κ s = τ ∧
      0 < t μ κ s ∧ 0 < qden μ κ s ∧ t μ κ s * M μ κ s = 1 - τ ∧
      M μ κ s = (∑ i, μ.p i * F μ κ s (μ.x i)) ∧
      1 - h μ s / κ = 1 - (1 - σ μ κ s * M μ κ s) / κ ∧
      0 < speed μ κ s ∧ HasDerivAt (σ μ κ) (speed μ κ s) s ∧
      HasDerivAt (M μ κ) (M' μ κ s * speed μ κ s) s ∧
      (∀ x : ℝ, 0 ≤ x → HasDerivAt (fun r => F μ κ r x) (F' μ κ s x * speed μ κ s) s) ∧
      StrictMonoOn (cost μ κ s) (Set.Icc (0:ℝ) 2) ∧
      (∀ x z : ℝ, 0 ≤ z → z < x → x ≤ 2 →
        0 < (7/120) * (y s x - y s z) ∧
        (7/120) * (y s x - y s z) ≤ v μ κ s * (cost μ κ s x - cost μ κ s z)) ∧
      343/5888 * τ * (∑ i, μ.p i * (μ.x i - 1)^2) ≤
        ∑ i, μ.p i * ((μ.x i - (2 - μ.x i)) * cost μ κ s (μ.x i)) := by
  obtain ⟨s, ⟨hs, he, hmono, hpair, hgap⟩, _⟩ := reversal μ hκ hτ hτ'
  have ht := he.le.trans hτ'
  have hp := (scale_bounds μ hκ hs).1
  obtain ⟨_, _, heps, hd, _⟩ := bounds μ hκ hs ht
  have hv : 0 < v μ κ s := by unfold v; linarith
  have htpos : 0 < t μ κ s := sub_pos.mpr (sigma_lower μ hκ (s_lower μ hκ hs ht)).2
  have hD : 0 < qden μ κ s := by
    rw [qden_eq μ hκ hs]
    exact div_pos (mul_pos hv hd) hp
  have hh : t μ κ s * M μ κ s = 1 - τ := by
    rw [← he]
    unfold t M ratio v ε
    field_simp
    ring
  have ha : 1 - h μ s / κ = 1 - (1 - σ μ κ s * M μ κ s) / κ := by
    unfold M
    rw [mul_div_cancel₀ _ hp.ne', sub_sub_cancel]
  have hc : ∀ x : ℝ, 0 ≤ x → cost μ κ s x = K μ κ s x :=
    fun _ hx => (cost_eq μ hκ hs ht hx).symm
  refine ⟨s, ⟨hs, he, htpos, hD, hh, M_eq μ hκ hs, ha, speed_pos μ hκ hs,
    sigma_deriv μ hκ hs, M_deriv μ hκ hs, fun _ hx => F_deriv μ hκ hs hx,
    ?_, ?_, ?_⟩, ?_⟩
  · intro z hz x hx hzx
    rw [hc z hz.1, hc x hx.1]
    exact hmono hz hx hzx
  · intro x z hz hzx hx
    rw [hc x (hz.trans hzx.le), hc z hz]
    exact hpair x z hz hzx hx
  · simp_rw [fun i => hc (μ.x i) (μ.hx i)]
    exact hgap
  · intro r hr
    exact (unique_scale μ hκ hτ hτ').unique ⟨hr.1, hr.2.1⟩ ⟨hs, he⟩

end ICL
