import Alignment.ICLMain
import Mathlib.Algebra.BigOperators.Fin

/-! A sequence of positive, simple spectra with a dimension-free reflected gap. -/
noncomputable section
namespace ICL.Grid
variable {n : ℕ}

def node (i : Fin n) : ℝ := ((n:ℝ) + 2*i.val + 1)/(2*n)

theorem node_bounds (i : Fin n) : 1/2 < node i ∧ node i < 3/2 := by
  have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
  have h0 : (0:ℝ) ≤ i.val := by positivity
  have hn : (0:ℝ) < 2*n := by linarith
  unfold node
  exact ⟨(lt_div_iff₀ hn).mpr (by linarith), (div_lt_iff₀ hn).mpr (by linarith)⟩

theorem node_strict : StrictMono (@node n) := by
  intro i j hij
  have hl : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold node
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)

theorem node_reflect (i : Fin n) : node i.rev = 2 - node i := by
  have hrev : (i.rev.val:ℝ) + 1 + i.val = n := by
    exact_mod_cast (show i.rev.val + 1 + i.val = n by rw [Fin.val_rev]; omega)
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold node
  field_simp
  linarith

theorem node_first (n : ℕ) :
    (∑ i : Fin n, (i.val:ℝ)) = n*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

theorem node_second (n : ℕ) :
    (∑ i : Fin n, (i.val:ℝ)^2) = n*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

theorem node_mean (hn : 0 < n) :
    (∑ i : Fin n, 1/(n:ℝ) * node i) = 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold node
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, node_first]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  field_simp
  ring

def law (hn : 0 < n) : Law n where
  x := node
  p := fun _ => 1/(n:ℝ)
  hx := fun i => by linarith only [(node_bounds i).1]
  hx' := fun i => by linarith only [(node_bounds i).2]
  hp := fun _ => by positivity
  mass := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp [Finset.sum_const, nsmul_eq_mul, hn'.ne']
  mean := node_mean hn

theorem node_variance (hn : 0 < n) :
    (∑ i : Fin n, 1/(n:ℝ) * (node i-1)^2) = (1-1/(n:ℝ)^2)/12 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi (i : Fin n) : (node i-1)^2 =
      (4*(i.val:ℝ)^2 + (4-4*n)*i.val + (1-n)^2)/(4*(n:ℝ)^2) := by
    unfold node
    field_simp
    ring
  simp only [hi]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, node_first, node_second]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  field_simp
  ring

/-- At fixed sample ratio the gap stays uniformly positive in every dimension
at least two. The reflected cost uses precisely the reversed list. -/
theorem dimension_free (hn : 2 ≤ n) {κ τ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < τ)
    (ht' : τ ≤ 1/16) :
    ∃ s : ℝ, 0 < s ∧ ratio (law (by omega : 0 < n)) κ s = τ ∧
      (343/94208) * τ ≤ ∑ i : Fin n,
        (1/(n:ℝ)) * ((node i - node i.rev) * cost (law (by omega : 0 < n)) κ s (node i)) := by
  have hn' : 0 < n := by omega
  obtain ⟨s, ⟨hs,he,_,_,_,_,_,_,_,_,_,_,_,hg⟩, _⟩ :=
    finite_spectrum (law hn') hκ ht ht'
  refine ⟨s,hs,he,?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hu : 1/(n:ℝ)^2 ≤ 1/4 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hp
  have hl : 1/16 ≤ ∑ i : Fin n, 1/(n:ℝ) * (node i-1)^2 := by
    rw [node_variance hn']
    linarith only [hu]
  simp only [node_reflect]
  apply le_trans _ hg
  exact le_trans (le_of_eq (by ring : 343/94208*τ = 343/5888*τ*(1/16)))
    (mul_le_mul_of_nonneg_left hl (by positivity))

end ICL.Grid
