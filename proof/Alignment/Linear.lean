import Alignment.High

/-! The interval of increasing cost grows linearly with the noise variance.
The endpoint criterion also gives strict decrease beyond any larger slope. -/
noncomputable section
namespace ICLShort
open Filter Topology

variable {n : ℕ} (μ : Law n) {κ τ s d ρ α η : ℝ}

theorem noiseScale_noise_div (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    Tendsto (fun ρ => ρ / noiseScale μ κ α τ ρ) atTop (𝓝 (α * τ)) := by
  have hs := (noiseScale_limits μ hκ hα hτ hτ').2
  have hh := (noiseScale_moments μ hκ hα hτ hτ').1
  have he := (noiseScale_epsilon_b μ hκ hα hτ hτ').1
  have hi : Tendsto (fun ρ => 1 / noiseScale μ κ α τ ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := ((he.const_mul α).mul (hc.sub (hh.div_const κ))).sub hi
  simp only [zero_div, sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  obtain ⟨hs₀, hp, _⟩ := noiseScale_spec μ hκ hα hτ hτ' hρ
  have hd : 0 < δ α ρ := by unfold δ; positivity
  have hu := sub_pos.mpr (below_kappa μ hκ hs₀ (hd.trans hp))
  unfold ε σ δ
  field_simp [hu.ne']
  ring

theorem noiseScale_y_linear (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1)
    (hη : 0 ≤ η) :
    Tendsto (fun ρ => y (noiseScale μ κ α τ ρ) (η * ρ)) atTop
      (𝓝 (η * (α * τ) / (1 + η * (α * τ)))) := by
  have hs := (noiseScale_limits μ hκ hα hτ hτ').2
  have hu := (noiseScale_noise_div μ hκ hα hτ hτ').const_mul η
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine (hu.div (hc.add hu) (by positivity)).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hρ
  unfold y
  rw [Pi.div_apply, ← div_div_div_cancel_right₀ hρ.ne' (η * ρ), add_div, div_self hρ.ne',
    mul_div_assoc η ρ (noiseScale μ κ α τ ρ)]

/-- The transition slope, in units of eigenvalue per unit noise variance. -/
def transitionSlope (α τ : ℝ) : ℝ := (α - 2 - 2 * τ * (α - 1)) / (α ^ 2 * τ)

/-- At the endpoint ηρ, the limiting coefficient minus one has precisely
the sign of the difference between the transition slope and η. -/
theorem transitionSlope_identity (hα : 0 < α) (hτ : 0 < τ) (hη : 0 ≤ η) :
    ((1 - τ) * (1 - η * (α * τ) / (1 + η * (α * τ)) -
      η * (α * τ) / (1 + η * (α * τ))) - τ) * (α - 1) - 1 =
    (transitionSlope α τ - η) * (α ^ 2 * τ) / (1 + η * (α * τ)) := by
  unfold transitionSlope
  field_simp
  ring

/-- Any spectral interval whose right endpoint grows more slowly than
the transition slope has strictly increasing cost at high noise. -/
theorem high_noise_linear (hκ : 0 < κ) (hα : 2 < α) (hτ : 0 < τ)
    (hη : 0 ≤ η) (hη' : η < transitionSlope α τ) :
    ∀ᶠ ρ : ℝ in atTop, ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧
      ratio μ κ s (δ α ρ) = τ ∧
      StrictMonoOn (K μ κ s (δ α ρ) ρ) (Set.Icc (0:ℝ) (η * ρ)) := by
  have ha : 0 < α := by linarith
  have hα' : 0 < α - 1 := by linarith
  have hw := (lt_div_iff₀ (by positivity : 0 < α ^ 2 * τ)).mp
    (show 0 < (α - 2 - 2 * τ * (α - 1)) / (α ^ 2 * τ) from hη.trans_lt hη')
  have ht : τ < 1 := by
    have hu := (lt_div_iff₀ (by positivity : 0 < 2 * (α - 1))).mpr
      (show τ * (2 * (α - 1)) < α - 2 by linarith only [hw])
    exact hu.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hy := noiseScale_y_linear μ hκ ha hτ ht hη
  have hend := noiseScale_endpoint μ hκ ha hτ ht (L := fun ρ => η * ρ) hy
  have hgain := div_pos (mul_pos (sub_pos.mpr hη') (by positivity : 0 < α ^ 2 * τ))
    (by positivity : 0 < 1 + η * (α * τ))
  rw [← transitionSlope_identity ha hτ hη] at hgain
  have hlim := sub_pos.mp hgain
  filter_upwards [eventually_gt_atTop (0 : ℝ), hend.eventually_const_lt hlim,
    (noiseScale_response μ hκ ha hτ ht).eventually_const_lt hα'] with ρ hρ hcoef hr
  obtain ⟨hs₀, hp, he⟩ := noiseScale_spec μ hκ ha hτ ht hρ
  have hd : 0 < δ α ρ := by unfold δ; positivity
  refine ⟨noiseScale μ κ α τ ρ,
    ⟨hs₀, hp, he, strict_increase μ hκ hs₀ hd hp hr hcoef⟩, ?_⟩
  rintro t ⟨ht₀, htp, hte, _⟩
  exact (unique_scale μ hκ hd hτ ht).unique ⟨ht₀, htp, hte⟩ ⟨hs₀, hp, he⟩

/-- A negative endpoint derivative controls all secants to its right. -/
theorem strict_decrease_from {L : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d)
    (hp : d < σ μ κ s) (hL : 0 ≤ L) (hr : 0 < R μ κ s d ρ)
    (hl : ((1 - ε μ κ s d) * b μ κ s * (1 - y s L - y s L) - ε μ κ s d) *
      R μ κ s d ρ < 1) :
    StrictAntiOn (K μ κ s d ρ) (Set.Ici L) := by
  intro z hz x _ hzx
  have he : 0 < 1 - ε μ κ s d := sub_pos.mpr ((div_lt_one (hd.trans hp)).mpr hp)
  have hy := y_lt hs (hL.trans hz) hzx
  have hLz : y s L ≤ y s z := by
    rcases (show L ≤ z from hz).eq_or_lt with heq | hlt
    · rw [heq]
    · exact (y_lt hs hL hlt).le
  have hby := b_bounds μ hκ hs (below_kappa μ hκ hs (hd.trans hp))
  have hb := hby.1.trans_le hby.2.1
  have hcoef : ((1 - ε μ κ s d) * b μ κ s * (1 - y s z - y s x) - ε μ κ s d) *
      R μ κ s d ρ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub
        (mul_le_mul_of_nonneg_left (by linarith only [hy, hLz]) (mul_pos he hb).le)
        (le_refl _)) hr.le) hl
  unfold K
  apply (div_lt_div_iff_of_pos_right he).mpr
  linarith only [mul_lt_mul_of_pos_right hcoef (sub_pos.mpr hy)]

/-- Above the transition slope the entire tail is strictly decreasing. -/
theorem high_noise_linear_tail (hκ : 0 < κ) (hα : 2 < α) (hτ : 0 < τ) (hτ' : τ < 1)
    (hη : 0 ≤ η) (hη' : transitionSlope α τ < η) :
    ∀ᶠ ρ : ℝ in atTop, ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧
      ratio μ κ s (δ α ρ) = τ ∧
      StrictAntiOn (K μ κ s (δ α ρ) ρ) (Set.Ici (η * ρ)) := by
  have ha : 0 < α := by linarith
  have hα' : 0 < α - 1 := by linarith
  have hy := noiseScale_y_linear μ hκ ha hτ hτ' hη
  have hend := noiseScale_endpoint μ hκ ha hτ hτ' (L := fun ρ => η * ρ) hy
  have hgain := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hη') (by positivity : 0 < α ^ 2 * τ))
    (by positivity : 0 < 1 + η * (α * τ))
  rw [← transitionSlope_identity ha hτ hη] at hgain
  have hlim := sub_neg.mp hgain
  filter_upwards [eventually_gt_atTop (0 : ℝ), hend.eventually (gt_mem_nhds hlim),
    (noiseScale_response μ hκ ha hτ hτ').eventually_const_lt hα'] with ρ hρ hcoef hr
  obtain ⟨hs₀, hp, he⟩ := noiseScale_spec μ hκ ha hτ hτ' hρ
  have hd : 0 < δ α ρ := by unfold δ; positivity
  refine ⟨noiseScale μ κ α τ ρ,
    ⟨hs₀, hp, he, strict_decrease_from μ hκ hs₀ hd hp (mul_nonneg hη hρ.le) hr hcoef⟩, ?_⟩
  rintro t ⟨ht₀, htp, hte, _⟩
  exact (unique_scale μ hκ hd hτ hτ').unique ⟨ht₀, htp, hte⟩ ⟨hs₀, hp, he⟩

end ICLShort
