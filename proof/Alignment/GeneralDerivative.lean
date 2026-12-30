import Alignment.GeneralResolvent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Derivatives at fixed spectrum and κ. We first differentiate in s, then
invert σ(s) locally and differentiate M and F in the original variable σ. -/
noncomputable section
namespace ICLShort
open Filter

variable {n : ℕ} (μ : Law n) {κ s x : ℝ}

def speed (κ s : ℝ) : ℝ := 1 - h₂ μ s / κ

theorem speed_pos (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) : 0 < speed μ κ s := by
  obtain ⟨_, hh, _, _⟩ := moments μ hs
  exact sub_pos.mpr ((div_lt_one hκ).mpr (hh.trans_lt (below_kappa μ hκ hs hp)))

theorem speed_id (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    b μ κ s * speed μ κ s * s = σ μ κ s := by
  obtain ⟨_, hh, _, _⟩ := moments μ hs
  have hn := sub_pos.mpr (hh.trans_lt (below_kappa μ hκ hs hp))
  unfold b speed σ
  field_simp

theorem y_deriv (hs : 0 < s) (hx : 0 ≤ x) :
    HasStrictDerivAt (fun r : ℝ => y r x) ((y s x ^ 2 - y s x) / s) s := by
  have hx' := add_pos_of_pos_of_nonneg hs hx
  have hd := (hasStrictDerivAt_const s x).fun_div ((hasStrictDerivAt_id s).add_const x) hx'.ne'
  convert hd using 1
  · rfl
  unfold y
  change _ = (0 * (s + x) - x * 1) / (s + x)^2
  field_simp
  ring

theorem h_deriv (hs : 0 < s) :
    HasStrictDerivAt (h μ) ((h₂ μ s - h μ s) / s) s := by
  have hd := HasStrictDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => (y_deriv hs (μ.hx i)).const_mul (μ.p i))
  convert hd using 1
  · rfl
  unfold h₂ h
  simp_rw [← mul_div_assoc, mul_sub]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

theorem sigma_deriv (hκ : 0 < κ) (hs : 0 < s) :
    HasStrictDerivAt (σ μ κ) (speed μ κ s) s := by
  have hd := (hasStrictDerivAt_id s).mul (((h_deriv μ hs).div_const κ).const_sub 1)
  convert hd using 1
  · rfl
  unfold speed
  simp only [id_eq]
  field_simp
  ring

theorem F_deriv (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) (hx : 0 ≤ x) :
    HasDerivAt (fun r => F μ κ r x) (F' μ κ s x * speed μ κ s) s := by
  have hd := ((y_deriv hs hx).hasDerivAt.const_sub 1).fun_div (sigma_deriv μ hκ hs).hasDerivAt hp.ne'
  have he : (fun r => F μ κ r x) =ᶠ[nhds s] (fun r => (1 - y r x) / σ μ κ r) :=
    Filter.eventually_of_mem (lt_mem_nhds hs) fun r hr => F_eq μ hr hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  unfold F'
  field_simp
  rw [← speed_id μ hκ hs hp]
  ring

theorem M_deriv (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    HasDerivAt (M μ κ) (M' μ κ s * speed μ κ s) s := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => (F_deriv μ hκ hs hp (μ.hx i)).const_mul (μ.p i))
  have he : (M μ κ) =ᶠ[nhds s] (fun r => ∑ i, μ.p i * F μ κ r (μ.x i)) :=
    Filter.eventually_of_mem (lt_mem_nhds hs) fun r hr => M_eq μ hr
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [M'_eq, Finset.sum_mul]
  simp_rw [mul_assoc]
  exact hd

/-- A common local inverse for every direction, with both derivative identities
in the original effective-noise coordinate. -/
theorem noise_derivatives (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    ∃ g : ℝ → ℝ, g (σ μ κ s) = s ∧
      (∀ᶠ u in nhds (σ μ κ s), 0 < g u ∧ σ μ κ (g u) = u) ∧
      HasDerivAt g (speed μ κ s)⁻¹ (σ μ κ s) ∧
      HasDerivAt (fun u => M μ κ (g u)) (M' μ κ s) (σ μ κ s) ∧
      ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun u => F μ κ (g u) x) (F' μ κ s x) (σ μ κ s) := by
  have hd := sigma_deriv μ hκ hs
  have hn := (speed_pos μ hκ hs hp).ne'
  let g := hd.localInverse (σ μ κ) (speed μ κ s) s hn
  have hgs : g (σ μ κ s) = s := (hd.eventually_left_inverse hn).self_of_nhds
  have hg : HasDerivAt g (speed μ κ s)⁻¹ (σ μ κ s) := (hd.to_localInverse hn).hasDerivAt
  have hp' : ∀ᶠ u in nhds (σ μ κ s), 0 < g u :=
    hg.continuousAt.eventually (lt_mem_nhds (hgs.symm ▸ hs : 0 < g (σ μ κ s)))
  refine ⟨g, hgs, hp'.and (hd.eventually_right_inverse hn), hg, ?_, ?_⟩
  · have hm : HasDerivAt (M μ κ) (M' μ κ s * speed μ κ s) (g (σ μ κ s)) := by
      rw [hgs]
      exact M_deriv μ hκ hs hp
    simpa only [Function.comp_def, mul_assoc, mul_inv_cancel₀ hn, mul_one] using hm.comp _ hg
  · intro x hx
    have hf : HasDerivAt (fun r => F μ κ r x) (F' μ κ s x * speed μ κ s) (g (σ μ κ s)) := by
      rw [hgs]
      exact F_deriv μ hκ hs hp hx
    simpa only [Function.comp_def, mul_assoc, mul_inv_cancel₀ hn, mul_one] using hf.comp _ hg

end ICLShort
