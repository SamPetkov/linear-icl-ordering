import Alignment.BorelReversal
import Alignment.BorelSmall

/-! Spectral order and asymptotic expansion stated in the original
implicit variables. Both conclusions apply to the actual derivative-based
cost, with the local branch constructed from the input law. -/
noncomputable section
open MeasureTheory Filter Set
namespace ICLBorel

variable {L : ℝ} (μ : Law L) {κ α ρ : ℝ}

/-- Along the implicit branch, differentiating A includes the factor
σ multiplying the derivative of M. -/
theorem coefficient_derivative {u : ℝ} {a : ℝ → ℝ} (hb : branch μ κ u a)
    (hm : DifferentiableAt ℝ (rawM μ a) u) :
    HasDerivAt a ((rawM μ a u + u * deriv (rawM μ a) u) / κ) u := by
  have he : a =ᶠ[nhds u] (fun t => 1 - (1 - t * rawM μ a t) / κ) :=
    hb.mono fun _ h => h.2
  have hd := ((((hasDerivAt_id' u).mul hm.hasDerivAt).const_sub 1).div_const κ).const_sub 1
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [Pi.mul_apply, one_mul, neg_div, neg_neg] using hd

/-- The noise and sample ratio may vary, while κ and α stay fixed.
The quantification over S allows comparisons only on the spectrum. -/
theorem threshold_on_spectrum (hκ : 0 < κ) (hα : 0 < α)
    (hn : ¬ (∀ᵐ x ∂μ.dist, x = 1)) :
    2 < α ↔
      ∃ ρ τ : ℝ, 0 ≤ ρ ∧ 0 < τ ∧ τ < 1 ∧
        ∃ (p : ℝ × ℝ) (A : ℝ → ℝ) (S : Set ℝ), solves μ κ (δ α ρ) τ p ∧
          branch μ κ (p.2+δ α ρ) A ∧ (∀ᵐ x ∂μ.dist, x ∈ S) ∧
          StrictMonoOn (rawCost μ A (p.2+δ α ρ) (δ α ρ) ρ τ) S := by
  constructor
  · intro ha
    have hL : 0 < L := by linarith only [limit_ge_one μ]
    obtain ⟨r,t,hr,ht,ht',p,A,hp,hA,ho⟩ := (context_threshold μ hκ hα hL).mp ha
    exact ⟨r,t,hr,ht,ht',p,A,Icc 0 L,hp,hA,μ.support,ho⟩
  · rintro ⟨r,t,hr,ht,ht',p,A,S,hp,hA,hS,ho⟩
    by_contra hn'
    obtain ⟨p', hp', _, hanti⟩ := (original_short μ hκ hα (le_of_not_gt hn') hr ht ht').exists
    have hd : 0 < δ α r := by unfold δ; positivity
    obtain rfl := (unique_original μ hκ hd ht ht').unique hp' hp
    obtain ⟨x, hx, hx'⟩ := (hS.and μ.support).exists
    have he : (fun y : ℝ => y) =ᵐ[μ.dist] (fun _ => x) := by
      filter_upwards [hS, μ.support] with y hy hy'
      rcases lt_trichotomy y x with hlt | h | hgt
      · exact False.elim ((ho hy hx hlt).asymm (hanti A hA hy'.1 hx'.1 hlt))
      · exact h
      · exact False.elim ((ho hx hy hgt).asymm (hanti A hA hx'.1 hy'.1 hgt))
    have hmean : 1 = x := by simpa [μ.mean] using integral_congr_ae he
    exact hn (he.mono fun _ hy => hy.trans hmean.symm)

/-- Uniform O(τ²) with no separation condition on the two directions.
The original fixed point is unique and the estimate holds on every branch. -/
theorem small_ratio_raw (hκ : 0 < κ) (hα : 0 < α) (hρ : 0 ≤ ρ) :
    let d := δ α ρ
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃! p : ℝ × ℝ, solves μ κ d τ p ∧ (∃ A, branch μ κ (p.2+d) A) ∧
        ∀ A, branch μ κ (p.2+d) A →
          ∀ x ∈ Icc (0:ℝ) L, ∀ z ∈ Icc (0:ℝ) L, x ≠ z →
            |(rawCost μ A (p.2+d) d ρ τ x - rawCost μ A (p.2+d) d ρ τ z)/(x-z)
              - (ρ - 1 - 2*d)/(1+d)^2 * τ| ≤ C * τ^2 := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  have hL : 0 ≤ L := by linarith only [limit_ge_one μ]
  obtain ⟨C,t,hC,ht,ht',hb⟩ := small_ratio_expansion μ hκ hα hρ hL
  refine ⟨C,t,hC,ht,ht',?_⟩
  intro τ hτ hτ'
  have hu := hτ'.trans_le ht'
  obtain ⟨s,⟨hs,hp,he,hb'⟩,_⟩ := hb τ hτ hτ'
  have hsol := as_original μ hs hd hp he
  refine ⟨original μ κ s (δ α ρ), ⟨hsol, ?_, ?_⟩,
    fun _ h => (unique_original μ hκ hd hτ hu).unique h.1 hsol⟩
  · dsimp only [original, tEff]
    rw [sub_add_cancel]
    exact branches_exist μ hκ hs (hd.trans hp)
  · dsimp only [original, tEff]
    rw [sub_add_cancel]
    intro A hA x hx z hz hne
    have hσ := hd.trans hp
    rw [rawCost_eq μ hκ hs hσ hA hx.1, rawCost_eq μ hκ hs hσ hA hz.1,
        cost_eq μ hκ hs hd hp he hx.1, cost_eq μ hκ hs hd hp he hz.1]
    exact hb' x hx z hz hne

end ICLBorel
