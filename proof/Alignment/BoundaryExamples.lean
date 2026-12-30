import Alignment.ShortScale
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Two counterexamples to stronger interpretations of the sample-ratio threshold.
Both are empirical laws with four equal weights, α = 80, κ = 1, τ = 9/16. -/
noncomputable section
namespace ICLShort.BoundaryExamples

theorem above_threshold :
    (80 - 2 : ℝ) / (2 * (80 - 1)) = 39/79 ∧
    (39 : ℝ)/79 < 9/16 ∧ (9 : ℝ)/16 < 1 := by
  norm_num

/-- A simple positive spectrum. -/
def simple : Law 4 where
  x := ![2/9, 2/3, 10/9, 2]
  p := fun _ => 1/4
  hx := by intro i; fin_cases i <;> norm_num
  hp := by intro i; norm_num
  mass := by norm_num [Fin.sum_univ_four]
  mean := by norm_num [Fin.sum_univ_four]

/-- Three of the four eigenvalues coincide at the top. -/
def repeated : Law 4 where
  x := ![1/9, 35/27, 35/27, 35/27]
  p := fun _ => 1/4
  hx := by intro i; fin_cases i <;> norm_num
  hp := by intro i; norm_num
  mass := by norm_num [Fin.sum_univ_four]
  mean := by norm_num [Fin.sum_univ_four]

theorem simple_strict : StrictMono simple.x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert hij; decide) | norm_num [simple]

theorem simple_moments :
    h simple (2/3) = 17/32 ∧ h₂ simple (2/3) = 81/256 := by
  norm_num [h, h₂, simple, y, Fin.sum_univ_four]

theorem repeated_moments :
    h repeated (7/9) = 1/2 ∧ h₂ repeated (7/9) = 19/64 := by
  norm_num [h, h₂, repeated, y, Fin.sum_univ_four]

theorem simple_scale :
    0 < (2:ℝ)/3 ∧ δ 80 (2/3) = 1/48 ∧ σ simple 1 (2/3) = 5/16 ∧
    δ 80 (2/3) < σ simple 1 (2/3) ∧ ratio simple 1 (2/3) (δ 80 (2/3)) = 9/16 := by
  norm_num [ratio, ε, δ, σ, simple_moments.1]

theorem repeated_scale :
    0 < (7:ℝ)/9 ∧ 0 < (26:ℝ)/9 ∧ δ 80 (26/9) = 7/144 ∧ σ repeated 1 (7/9) = 7/18 ∧
    δ 80 (26/9) < σ repeated 1 (7/9) ∧ ratio repeated 1 (7/9) (δ 80 (26/9)) = 9/16 := by
  norm_num [ratio, ε, δ, σ, repeated_moments.1]

theorem simple_gaps :
    K simple 1 (2/3) (δ 80 (2/3)) (2/3) (2/3) -
      K simple 1 (2/3) (δ 80 (2/3)) (2/3) (2/9) = 41/840 ∧
    K simple 1 (2/3) (δ 80 (2/3)) (2/3) 2 -
      K simple 1 (2/3) (δ 80 (2/3)) (2/3) (10/9) = -(157/240) := by
  norm_num [K, ε, δ, σ, R, den, b, θ, y, simple_moments.1, simple_moments.2]

theorem repeated_gap :
    K repeated 1 (7/9) (δ 80 (26/9)) (26/9) (35/27) -
      K repeated 1 (7/9) (δ 80 (26/9)) (26/9) (1/9) = 96/833 := by
  norm_num [K, ε, δ, σ, R, den, b, θ, y, repeated_moments.1, repeated_moments.2]

/-- At the unique admissible scale the two extreme pairs have opposite signs. -/
theorem simple_signs :
    ∃! s : ℝ, 0 < s ∧ δ 80 (2/3) < σ simple 1 s ∧ ratio simple 1 s (δ 80 (2/3)) = 9/16 ∧
      K simple 1 s (δ 80 (2/3)) (2/3) (simple.x 0) <
        K simple 1 s (δ 80 (2/3)) (2/3) (simple.x 1) ∧
      K simple 1 s (δ 80 (2/3)) (2/3) (simple.x 3) <
        K simple 1 s (δ 80 (2/3)) (2/3) (simple.x 2) := by
  obtain ⟨hs, _, _, hp, he⟩ := simple_scale
  refine ⟨2/3, ⟨hs, hp, he, ?_, ?_⟩, ?_⟩
  · apply sub_pos.mp
    change 0 < K simple 1 (2/3) (δ 80 (2/3)) (2/3) (2/3) -
      K simple 1 (2/3) (δ 80 (2/3)) (2/3) (2/9)
    rw [simple_gaps.1]
    norm_num
  · apply sub_neg.mp
    change K simple 1 (2/3) (δ 80 (2/3)) (2/3) 2 -
      K simple 1 (2/3) (δ 80 (2/3)) (2/3) (10/9) < 0
    rw [simple_gaps.2]
    norm_num
  · intro s h
    exact (unique_scale simple (κ := 1) (d := δ 80 (2/3)) (τ := 9/16)
      (by norm_num) (by norm_num [δ]) (by norm_num) (by norm_num)).unique
        ⟨h.1, h.2.1, h.2.2.1⟩ ⟨hs, hp, he⟩

/-- At the unique admissible scale every pair of distinct values reverses. -/
theorem repeated_signs :
    ∃! s : ℝ, 0 < s ∧ δ 80 (26/9) < σ repeated 1 s ∧ ratio repeated 1 s (δ 80 (26/9)) = 9/16 ∧
      StrictMonoOn (K repeated 1 s (δ 80 (26/9)) (26/9)) (Set.range repeated.x) := by
  obtain ⟨hs, _, _, _, hp, he⟩ := repeated_scale
  refine ⟨7/9, ⟨hs, hp, he, ?_⟩, ?_⟩
  · have values : ∀ x ∈ Set.range repeated.x, x = 1/9 ∨ x = 35/27 := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> norm_num [repeated]
    intro x hx z hz hlt
    rcases values x hx with rfl | rfl <;> rcases values z hz with rfl | rfl <;>
      norm_num at hlt
    apply sub_pos.mp
    rw [repeated_gap]
    norm_num
  · intro s h
    exact (unique_scale repeated (κ := 1) (d := δ 80 (26/9)) (τ := 9/16)
      (by norm_num) (by norm_num [δ]) (by norm_num) (by norm_num)).unique
        ⟨h.1, h.2.1, h.2.2.1⟩ ⟨hs, hp, he⟩

end ICLShort.BoundaryExamples
