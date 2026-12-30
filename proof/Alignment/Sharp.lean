import Alignment.Ceiling
import Alignment.High

/-! Exact phase diagram for reversal of the whole simple spectrum. -/
noncomputable section
namespace ICLShort
open Filter

variable {n : ℕ} (μ : Law n) {κ α τ : ℝ}

/-- The costs increase strictly at all distinct spectral points of the same
training covariance, evaluated at one noise level and its admissible scale. -/
def Reverses (κ α τ ρ : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
    ∀ i j, μ.x i < μ.x j → K μ κ s (δ α ρ) ρ (μ.x i) < K μ κ s (δ α ρ) ρ (μ.x j)

theorem cutoff_iff (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    1 < (1-2*τ)*(α-1) ↔ 2 < α ∧ τ < (α-2)/(2*(α-1)) := by
  constructor
  · intro h
    have ha : 2 < α := by
      by_contra! ha
      rcases le_or_gt 1 α with hl | hl
      · linarith only [h, ha, mul_nonneg hτ.le (sub_nonneg.mpr hl)]
      · linarith only [h, hα, mul_nonneg (sub_nonneg.mpr hτ'.le) (sub_nonneg.mpr hl.le)]
    exact ⟨ha, (lt_div_iff₀ (by linarith)).mpr (by linarith only [h])⟩
  · rintro ⟨ha,ht⟩
    linarith only [(lt_div_iff₀ (by linarith only [ha] : 0 < 2*(α-1))).mp ht]

theorem eventually_reverses (hn : 2 ≤ n) (hκ : 0 < κ)
    (hα : 2 < α) (hτ : 0 < τ) (hτ' : τ < (α-2)/(2*(α-1))) :
    ∀ᶠ ρ : ℝ in atTop, Reverses μ κ α τ ρ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) μ.x
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hm : ∀ k, μ.x k ∈ Set.Icc (0:ℝ) (μ.x i) :=
    fun k => ⟨μ.hx k, hi k (Finset.mem_univ _)⟩
  filter_upwards [high_noise μ hκ hα hτ hτ' (μ.x i)] with ρ hρ
  obtain ⟨s, ⟨hs,hd,ht,hmono⟩, _⟩ := hρ
  exact ⟨s, hs, hd, ht, fun j k hjk => hmono (hm j) (hm k) hjk⟩

theorem reversal_iff (hn : 2 ≤ n) (hinj : Function.Injective μ.x)
    (hp : ∀ i, μ.p i ≤ 1/2) (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    (∃ ρ : ℝ, 0 ≤ ρ ∧ Reverses μ κ α τ ρ) ↔
      2 < α ∧ τ < (α-2)/(2*(α-1)) := by
  constructor
  · rintro ⟨ρ, hr, s, hs, hd, ht, hm⟩
    apply (cutoff_iff hα hτ hτ').mp
    by_contra! h
    obtain ⟨i,j,hij,hrest⟩ := largest_pair μ hn hinj
    exact (top_order μ hκ hα hr hs hd ht h (hp i) hij hrest).not_ge (hm j i hij).le
  · rintro ⟨ha,ht⟩
    exact ((eventually_ge_atTop (0:ℝ)).and (eventually_reverses μ hn hκ ha hτ ht)).exists

theorem empirical_reversal_iff (hn : 2 ≤ n) (hinj : Function.Injective μ.x)
    (hp : ∀ i, μ.p i = 1/(n:ℝ)) (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    (∃ ρ : ℝ, 0 ≤ ρ ∧ Reverses μ κ α τ ρ) ↔
      2 < α ∧ τ < (α-2)/(2*(α-1)) := by
  apply reversal_iff μ hn hinj _ hκ hα hτ hτ'
  intro i
  rw [hp i]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hn)

end ICLShort
