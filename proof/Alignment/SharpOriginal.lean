import Alignment.Sharp
import Alignment.GeneralNoise

/-! Spectral ordering using derivatives at the implicit fixed point. -/
noncomputable section
namespace ICLShort
variable {n : ℕ} (μ : Law n) {κ α τ ρ : ℝ}

def RawReverses (κ α τ ρ : ℝ) : Prop :=
  let d := δ α ρ
  ∃ p : ℝ × ℝ, solves μ κ d τ p ∧ (∃ A, branch μ κ (p.2+d) A) ∧
    ∀ A, branch μ κ (p.2+d) A → 0 < rawDen μ A (p.2+d) d τ ∧
      ∀ i j, μ.x i < μ.x j →
        rawCost μ A (p.2+d) d ρ τ (μ.x i) < rawCost μ A (p.2+d) d ρ τ (μ.x j)

theorem raw_reverses_iff (hκ : 0 < κ) (hα : 0 < α) (hρ : 0 ≤ ρ) :
    RawReverses μ κ α τ ρ ↔ Reverses μ κ α τ ρ := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  constructor
  · rintro ⟨p,hsol,⟨A,hb⟩,hall⟩
    have hm := (hall A hb).2
    obtain ⟨s,hs,hp,he,rfl⟩ := from_original μ hd hsol
    have hσ : (original μ κ s (δ α ρ)).2 + δ α ρ = σ μ κ s := sub_add_cancel _ _
    rw [hσ] at hb hm
    refine ⟨s,hs,hp,he,?_⟩
    intro i j hij
    have ht := hm i j hij
    rw [rawCost_eq μ hκ hs (hd.trans hp) hb (μ.hx i),
        rawCost_eq μ hκ hs (hd.trans hp) hb (μ.hx j),
        cost_eq μ hκ hs hd hp he (μ.hx i), cost_eq μ hκ hs hd hp he (μ.hx j)] at ht
    exact ht
  · rintro ⟨s,hs,hp,he,hm⟩
    have hσ : (original μ κ s (δ α ρ)).2 + δ α ρ = σ μ κ s := sub_add_cancel _ _
    refine ⟨_, as_original μ hs hd hp he, ?_, ?_⟩
    · rw [hσ]
      exact branches_exist μ hκ hs (hd.trans hp)
    · rw [hσ]
      intro A hb
      constructor
      · rw [rawDen_eq μ hκ hs (hd.trans hp) hb]
        exact qden_pos μ hκ hs hd hp he
      intro i j hij
      rw [rawCost_eq μ hκ hs (hd.trans hp) hb (μ.hx i),
          rawCost_eq μ hκ hs (hd.trans hp) hb (μ.hx j),
          cost_eq μ hκ hs hd hp he (μ.hx i), cost_eq μ hκ hs hd hp he (μ.hx j)]
      exact hm i j hij

/-- Theorem 6 in the original cost, for empirical spectra with no ties. -/
theorem sharp_original_iff (hn : 2 ≤ n) (hinj : Function.Injective μ.x)
    (hp : ∀ i, μ.p i = 1/(n:ℝ)) (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    (∃ ρ : ℝ, 0 ≤ ρ ∧ RawReverses μ κ α τ ρ) ↔
      2 < α ∧ τ < (α-2)/(2*(α-1)) := by
  rw [← empirical_reversal_iff μ hn hinj hp hκ hα hτ hτ']
  exact exists_congr fun _ => and_congr_right (fun hr => raw_reverses_iff μ hκ hα hr)

end ICLShort
