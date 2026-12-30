import Alignment.SharpOriginal

/-! Section 7, last paragraph. Only the mass at the largest support point
enters the obstruction. Other atoms may have mass above one half. -/
namespace ICLShort
open Filter

variable {n : ℕ} (μ : Law n) {κ α τ : ℝ}

/-- The fixed-ratio threshold for a finite distribution, indexed once per
support point. The weight restriction concerns only its maximum. -/
theorem sharp_top_mass_iff (hn : 2 ≤ n) (hinj : Function.Injective μ.x)
    (htop : ∀ i, (∀ k, μ.x k ≤ μ.x i) → μ.p i ≤ 1/2)
    (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    (∃ ρ : ℝ, 0 ≤ ρ ∧ RawReverses μ κ α τ ρ) ↔
      2 < α ∧ τ < (α-2)/(2*(α-1)) := by
  constructor
  · rintro ⟨ρ, hr, hrev⟩
    obtain ⟨s, hs, hd, ht, hm⟩ := (raw_reverses_iff μ hκ hα hr).mp hrev
    apply (cutoff_iff hα hτ hτ').mp
    by_contra! h
    obtain ⟨i, j, hij, hrest⟩ := largest_pair μ hn hinj
    have himax : ∀ k, μ.x k ≤ μ.x i := by
      intro k
      by_cases he : k = i
      · exact le_of_eq (congrArg μ.x he)
      · exact (hrest k he).trans hij.le
    exact (top_order μ hκ hα hr hs hd ht h (htop i himax) hij hrest).not_ge (hm j i hij).le
  · rintro ⟨ha, ht⟩
    obtain ⟨ρ, hr, hrev⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (eventually_reverses μ hn hκ ha hτ ht)).exists
    exact ⟨ρ, hr, (raw_reverses_iff μ hκ hα hr).mpr hrev⟩

/-- In the admissible region the original cost reverses for all large noise
levels, without weight or simplicity assumptions. -/
theorem eventually_raw_reverses (hn : 2 ≤ n) (hκ : 0 < κ) (ha : 2 < α)
    (ht : 0 < τ) (hc : τ < (α-2)/(2*(α-1))) :
    ∀ᶠ ρ : ℝ in atTop, RawReverses μ κ α τ ρ := by
  exact ((eventually_ge_atTop (0:ℝ)).and (eventually_reverses μ hn hκ ha ht hc)).mono
    fun _ h => (raw_reverses_iff μ hκ (by linarith only [ha]) h.1).mpr h.2

end ICLShort
