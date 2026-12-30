import Alignment.ICLResolvent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Derivatives along the spectral parameter s, including the variation of A. -/
noncomputable section
namespace ICL

variable {n : ℕ} (μ : Law n) {κ s x : ℝ}

def speed (κ s : ℝ) : ℝ := 1 - h₂ μ s / κ

theorem speed_pos (hκ : 1 ≤ κ) (hs : 0 < s) : 0 < speed μ κ s := by
  obtain ⟨_, hh, h1, _, _⟩ := moments μ hs
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < κ)).mpr (by linarith))

theorem speed_id (hκ : 1 ≤ κ) (hs : 0 < s) :
    b μ κ s * speed μ κ s * s = σ μ κ s := by
  have hk : 0 < κ := by linarith
  obtain ⟨_, hh, h1, _, _⟩ := moments μ hs
  have hp : 0 < κ - h₂ μ s := by linarith
  unfold b speed σ
  field_simp

theorem y_deriv (hs : 0 < s) (hx : 0 ≤ x) :
    HasDerivAt (fun r : ℝ => y r x) ((y s x ^ 2 - y s x) / s) s := by
  have hx' := add_pos_of_pos_of_nonneg hs hx
  have hd := (hasDerivAt_const s x).fun_div ((hasDerivAt_id' s).add_const x) hx'.ne'
  convert hd using 1
  · rfl
  unfold y
  field_simp
  ring

theorem h_deriv (hs : 0 < s) :
    HasDerivAt (h μ) ((h₂ μ s - h μ s) / s) s := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => (y_deriv hs (μ.hx i)).const_mul (μ.p i))
  convert hd using 1
  · rfl
  unfold h₂ h
  simp_rw [← mul_div_assoc, mul_sub]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

theorem sigma_deriv (hκ : 1 ≤ κ) (hs : 0 < s) :
    HasDerivAt (σ μ κ) (speed μ κ s) s := by
  have hk : 0 < κ := by linarith
  have hd := (hasDerivAt_id' s).mul (((h_deriv μ hs).div_const κ).const_sub 1)
  convert hd using 1
  · rfl
  unfold speed
  field_simp
  ring

theorem F_deriv (hκ : 1 ≤ κ) (hs : 0 < s) (hx : 0 ≤ x) :
    HasDerivAt (fun r => F μ κ r x) (F' μ κ s x * speed μ κ s) s := by
  have hp := (scale_bounds μ hκ hs).1
  have hd := ((y_deriv hs hx).const_sub 1).fun_div (sigma_deriv μ hκ hs) hp.ne'
  have he : (fun r => F μ κ r x) =ᶠ[nhds s] (fun r => (1 - y r x) / σ μ κ r) :=
    Filter.eventually_of_mem (lt_mem_nhds hs) fun r hr => F_eq μ hκ hr hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  unfold F'
  field_simp
  rw [← speed_id μ hκ hs]
  ring

theorem M_deriv (hκ : 1 ≤ κ) (hs : 0 < s) :
    HasDerivAt (M μ κ) (M' μ κ s * speed μ κ s) s := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => (F_deriv μ hκ hs (μ.hx i)).const_mul (μ.p i))
  have he : (M μ κ) =ᶠ[nhds s] (fun r => ∑ i, μ.p i * F μ κ r (μ.x i)) :=
    Filter.eventually_of_mem (lt_mem_nhds hs) fun r hr => M_eq μ hκ hr
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [M'_eq, Finset.sum_mul]
  simp_rw [mul_assoc]
  exact hd

end ICL
