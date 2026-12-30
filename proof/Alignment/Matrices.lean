import Alignment.Grid
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The quantitative test on actual covariance matrices, in any supplied
orthonormal eigenbasis. The risk is the deterministic trace expression. -/
noncomputable section
namespace ICL.Grid
open Matrix
open scoped Matrix ComplexOrder
variable {n : ℕ}

def spectral (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :=
  U * diagonal x * Uᴴ

def risk (a b : ℝ) (K T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  a + b * trace T + (1/(n:ℝ)) * trace (T * K)

variable (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᴴ * U = 1)
include hU

theorem trace_spectral (x : Fin n → ℝ) : trace (spectral U x) = ∑ i, x i := by
  unfold spectral
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

theorem spectral_mul (x y : Fin n → ℝ) :
    spectral U x * spectral U y = spectral U (fun i => x i * y i) := by
  unfold spectral
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * diagonal x) Uᴴ U,
      hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal x) (diagonal y), diagonal_mul_diagonal]

theorem risk_difference (a b : ℝ) (x y k : Fin n → ℝ) (he : ∑ i, x i = ∑ i, y i) :
    risk a b (spectral U k) (spectral U x) - risk a b (spectral U k) (spectral U y) =
      ∑ i, 1/(n:ℝ)*((x i-y i)*k i) := by
  simp only [risk, spectral_mul U hU, trace_spectral U hU, he, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- The two equal-trace positive test covariances are the training covariance
and its reflection. Their deterministic risk gap is uniform in dimension. -/
theorem reversed_matrix_gap (hU' : U * Uᴴ = 1) (hn : 2 ≤ n) {κ τ : ℝ}
    (hκ : 1 ≤ κ) (ht : 0 < τ) (ht' : τ ≤ 1/16) :
    let C := spectral U node
    let T := spectral U (fun i => node i.rev)
    C.PosSemidef ∧ T.PosSemidef ∧ T = (2:ℕ) • (1 : Matrix (Fin n) (Fin n) ℝ) - C ∧
    trace C = n ∧ trace T = n ∧
    ∃ s : ℝ, 0 < s ∧ ratio (law (by omega : 0 < n)) κ s = τ ∧
      ∀ a b : ℝ,
        let M := spectral U (fun i => cost (law (by omega : 0 < n)) κ s (node i))
        (343/94208) * τ ≤ risk a b M C - risk a b M T := by
  have hn' : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have he : (∑ i : Fin n, node i) = (n:ℝ) := by
    have hh := node_mean hn'
    rw [← Finset.mul_sum] at hh
    field_simp at hh
    exact hh
  have he' : (∑ i : Fin n, node i.rev) = (n:ℝ) := by
    simp only [node_reflect, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, he]
    ring
  have hpos : (0 : Fin n → ℝ) ≤ node :=
    fun i => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (node_bounds i).1.le
  dsimp only
  refine ⟨(PosSemidef.diagonal hpos).mul_mul_conjTranspose_same U,
      (PosSemidef.diagonal (d:=fun i : Fin n => node i.rev) (fun i => hpos i.rev)).mul_mul_conjTranspose_same U,
      ?_, (trace_spectral U hU node).trans he, (trace_spectral U hU (fun i => node i.rev)).trans he', ?_⟩
  · have hdiag : diagonal (fun i : Fin n => node i.rev) =
        (2:ℕ) • (1 : Matrix (Fin n) (Fin n) ℝ) - diagonal node := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [node_reflect, two_smul]
        ring
      · simp [h, two_smul]
    unfold spectral
    rw [hdiag, two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.sub_mul, Matrix.add_mul, hU']
  · obtain ⟨s,hs,hτ,hg⟩ := dimension_free hn hκ ht ht'
    refine ⟨s,hs,hτ,?_⟩
    intro a b
    rw [risk_difference U hU a b node (fun i => node i.rev) (fun i => cost (law hn') κ s (node i)) (he.trans he'.symm)]
    exact hg

end ICL.Grid
