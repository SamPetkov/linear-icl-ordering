import Alignment.ShortScale
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The exact point marked in the directional cost plot. -/
noncomputable section
namespace ICLShort.Three

def spectrum : Law 3 where
  x := ![1/2, 1, 3/2]
  p := fun _ => 1/3
  hx := by intro i; fin_cases i <;> norm_num
  hp := by intro i; norm_num
  mass := by norm_num [Fin.sum_univ_three]
  mean := by norm_num [Fin.sum_univ_three]

theorem moments_at_point :
    h spectrum 24 = 2483/62475 ∧ h₂ spectrum 24 = 791713/433680625 := by
  norm_num [h, h₂, spectrum, y, Fin.sum_univ_three]

theorem middle_highest :
    ∃! s : ℝ, 0 < s ∧ δ 6 2 < σ spectrum 1 s ∧ ratio spectrum 1 s (δ 6 2) = 60553/999600 ∧
      s = 24 ∧
      let k := K spectrum 1 s (δ 6 2) 2
      393 < 10^6 * (k 1 - k (1/2)) ∧ 10^6 * (k 1 - k (1/2)) < 394 ∧
      -445 < 10^6 * (k (3/2) - k 1) ∧ 10^6 * (k (3/2) - k 1) < -444 := by
  refine ⟨24, ?_, fun _ hs => hs.2.2.2.1⟩
  norm_num [δ, ratio, K, ε, σ, R, den, b, θ, y, moments_at_point.1, moments_at_point.2]

end ICLShort.Three
