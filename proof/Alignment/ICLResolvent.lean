import Alignment.ICL
import Mathlib.Algebra.BigOperators.Field

/-!
Algebraic link with the pre-normalization cost in the manuscript.
Here M', F' are the closed expressions obtained after differentiation.
The operation of differentiating the resolvent is external to this file.
-/
noncomputable section
namespace ICL

variable {n : ℕ} (μ : Law n) {κ s x : ℝ}

def t (κ s : ℝ) : ℝ := σ μ κ s - 1/2
def M (κ s : ℝ) : ℝ := (1 - h μ s) / σ μ κ s
def M' (κ s : ℝ) : ℝ := (b μ κ s * θ μ s - (1 - h μ s)) / σ μ κ s ^ 2
def F (κ s x : ℝ) : ℝ := 1 / ((1 - h μ s / κ) * x + σ μ κ s)
def F' (κ s x : ℝ) : ℝ := (1 - y s x) * (b μ κ s * y s x - 1) / σ μ κ s ^ 2
def qnum (κ s : ℝ) : ℝ :=
  3 + σ μ κ s - σ μ κ s ^ 2 * M μ κ s -
    t μ κ s * (1 - 2 * σ μ κ s * M μ κ s - σ μ κ s ^ 2 * M' μ κ s)
def qden (κ s : ℝ) : ℝ :=
  ratio μ κ s - (1 - 2 * t μ κ s * M μ κ s - t μ κ s ^ 2 * M' μ κ s)
def q (κ s : ℝ) : ℝ := qnum μ κ s / qden μ κ s

theorem F_eq (hκ : 1 ≤ κ) (hs : 0 < s) (hx : 0 ≤ x) :
    F μ κ s x = (1 - y s x) / σ μ κ s := by
  have hp := (scale_bounds μ hκ hs).1
  have ha : 0 < 1 - h μ s / κ :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < κ)).mpr ((moments μ hs).2.2.1.trans_le hκ))
  have hm := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx) hp
  have hxp := add_pos_of_pos_of_nonneg hs hx
  have hy : 1 - y s x = s / (s + x) := by
    unfold y
    field_simp
    ring
  unfold F
  rw [hy, div_eq_div_iff hm.ne' hp.ne', div_mul_eq_mul_div, eq_div_iff hxp.ne']
  unfold σ
  ring

theorem M_eq (hκ : 1 ≤ κ) (hs : 0 < s) :
    M μ κ s = ∑ i, μ.p i * F μ κ s (μ.x i) := by
  simp_rw [fun i => F_eq μ hκ hs (μ.hx i), ← mul_div_assoc]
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

theorem qnum_eq (hκ : 1 ≤ κ) (hs : 0 < s) :
    qnum μ κ s = 3 + (1/2) * h μ s + t μ κ s * b μ κ s * θ μ s := by
  have hp := (scale_bounds μ hκ hs).1
  unfold qnum t M M'
  field_simp
  ring

theorem qden_eq (hκ : 1 ≤ κ) (hs : 0 < s) :
    qden μ κ s = v μ κ s * den μ κ s / σ μ κ s := by
  have hp := (scale_bounds μ hκ hs).1
  unfold qden ratio t v ε den M M'
  field_simp
  ring

theorem R_eq (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) :
    R μ κ s = v μ κ s * q μ κ s / σ μ κ s - 1 := by
  have hp := (scale_bounds μ hκ hs).1
  obtain ⟨_, _, he, hd, _⟩ := bounds μ hκ hs ht
  have hv : 0 < v μ κ s := by unfold v; linarith
  unfold R q
  rw [qnum_eq μ hκ hs, qden_eq μ hκ hs]
  field_simp
  unfold den t
  ring

theorem cost_eq (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio μ κ s ≤ 1/16) (hx : 0 ≤ x) :
    K μ κ s x = q μ κ s * F μ κ s x +
      (q μ κ s * t μ κ s - σ μ κ s ^ 2) * F' μ κ s x := by
  have hp := (scale_bounds μ hκ hs).1
  have hv : 0 < v μ κ s := by unfold v; linarith only [(bounds μ hκ hs ht).2.2.1]
  unfold K F'
  rw [R_eq μ hκ hs ht, F_eq μ hκ hs hx]
  field_simp
  unfold v ε t
  field_simp
  ring

end ICL
