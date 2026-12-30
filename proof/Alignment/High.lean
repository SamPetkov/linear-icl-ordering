import Alignment.ShortScale

/-! High noise at fixed ratio. All limits refer to the unique admissible
solution of the scalar equation. The law and all parameters other than
the noise level remain fixed throughout. -/
noncomputable section
namespace ICLShort
open Filter Topology

variable {n : ℕ} (μ : Law n) {κ τ s d ρ α : ℝ}

/-- Select the unique admissible root where it exists. Only positive
noise levels are needed, so the value elsewhere is irrelevant. -/
def noiseScale (κ α τ ρ : ℝ) : ℝ :=
  Classical.epsilon (fun s : ℝ =>
    0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ)

theorem noiseScale_spec (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1)
    (hρ : 0 < ρ) :
    0 < noiseScale μ κ α τ ρ ∧ δ α ρ < σ μ κ (noiseScale μ κ α τ ρ) ∧
      ratio μ κ (noiseScale μ κ α τ ρ) (δ α ρ) = τ := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  exact Classical.epsilon_spec (unique_scale μ hκ hd hτ hτ').exists

/-- The order of the three scales controls the high-noise limit. -/
theorem noiseScale_limits (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    Tendsto (fun ρ => σ μ κ (noiseScale μ κ α τ ρ)) atTop atTop ∧
    Tendsto (noiseScale μ κ α τ) atTop atTop := by
  have hd : Tendsto (δ α) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop (u * α)] with ρ hρ
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hp : Tendsto (fun ρ => σ μ κ (noiseScale μ κ α τ ρ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hd
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (noiseScale_spec μ hκ hα hτ hτ' hρ).2.1.le
  refine ⟨hp, tendsto_atTop_mono' _ ?_ hp⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  have hs := (noiseScale_spec μ hκ hα hτ hτ' hρ).1
  obtain ⟨hh₂, hh, _, _⟩ := moments μ hs
  exact mul_le_of_le_one_right hs.le (sub_le_self _ (div_nonneg (hh₂.trans hh) hκ.le))

/-- The first moment estimate is uniform over all finite unit-mean laws. -/
theorem noiseScale_moments (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    Tendsto (fun ρ => h μ (noiseScale μ κ α τ ρ)) atTop (𝓝 0) ∧
    Tendsto (fun ρ => h₂ μ (noiseScale μ κ α τ ρ)) atTop (𝓝 0) := by
  have hs := (noiseScale_limits μ hκ hα hτ hτ').2
  have hu : Tendsto (fun ρ => 1 / noiseScale μ κ α τ ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hp := hs.eventually (eventually_gt_atTop (0 : ℝ))
  have hh : Tendsto (fun ρ => h μ (noiseScale μ κ α τ ρ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hp] with ρ hρ
      obtain ⟨hl, hm, _, _⟩ := moments μ hρ
      exact hl.trans hm
    · filter_upwards [hp] with ρ hρ
      exact (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact (moments μ hρ).2.2.2)
  refine ⟨hh, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_⟩
  · filter_upwards [hp] with ρ hρ
    exact (moments μ hρ).1
  · filter_upwards [hp] with ρ hρ
    exact (moments μ hρ).2.1

theorem noiseScale_epsilon_b (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    Tendsto (fun ρ => ε μ κ (noiseScale μ κ α τ ρ) (δ α ρ)) atTop (𝓝 τ) ∧
    Tendsto (fun ρ => b μ κ (noiseScale μ κ α τ ρ)) atTop (𝓝 1) := by
  obtain ⟨hh, hh₂⟩ := noiseScale_moments μ hκ hα hτ hτ'
  have hc (z : ℝ) : Tendsto (fun _ : ℝ => z) atTop (𝓝 z) := tendsto_const_nhds
  constructor
  · have he := ((hc τ).sub hh).div ((hc 1).sub hh) (by simp : (1 : ℝ) - 0 ≠ 0)
    simp only [sub_zero, div_one] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    obtain ⟨hs, _, hr⟩ := noiseScale_spec μ hκ hα hτ hτ' hρ
    unfold ratio at hr
    symm
    apply (eq_div_iff (sub_pos.mpr (moments μ hs).2.2.1).ne').mpr
    linarith only [hr]
  · have hb := ((hc κ).sub hh).div ((hc κ).sub hh₂) (by simpa using hκ.ne' : κ - 0 ≠ 0)
    simp only [sub_zero, div_self hκ.ne'] at hb
    exact hb

/-- Division by σ makes every term of the response bounded. This algebraic
identity does not require any sign assumption on the original denominator. -/
theorem response_rescaled (hp : 0 < σ μ κ s) (hr : ρ = α * d - 1) :
    R μ κ s d ρ =
      (α * ε μ κ s d - 1 / σ μ κ s + ε μ κ s d * (2 * h μ s - 1)) /
      (ε μ κ s d * (1 - h μ s) + (1 - ε μ κ s d) * b μ κ s * θ μ s) := by
  unfold R den ε
  rw [hr, ← div_div_div_cancel_right₀ hp.ne']
  congr 1 <;> field_simp

theorem noiseScale_response (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1) :
    Tendsto (fun ρ => R μ κ (noiseScale μ κ α τ ρ) (δ α ρ) ρ) atTop (𝓝 (α - 1)) := by
  have hp := (noiseScale_limits μ hκ hα hτ hτ').1
  have hi : Tendsto (fun ρ => 1 / σ μ κ (noiseScale μ κ α τ ρ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  obtain ⟨hh, hh₂⟩ := noiseScale_moments μ hκ hα hτ hτ'
  obtain ⟨he, hb⟩ := noiseScale_epsilon_b μ hκ hα hτ hτ'
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hu := ((he.const_mul α).sub hi).add (he.mul ((hh.const_mul 2).sub hc))
  have hl := (he.mul (hc.sub hh)).add (((hc.sub he).mul hb).mul (hh.sub hh₂))
  have hlim := hu.div hl (by simpa using hτ.ne' :
      τ * (1 - 0) + (1 - τ) * 1 * (0 - 0) ≠ 0)
  rw [show (α * τ - 0 + τ * (2 * 0 - 1)) / (τ * (1 - 0) + (1 - τ) * 1 * (0 - 0)) =
    α - 1 by simp only [sub_zero, mul_zero, zero_sub, mul_one, add_zero]; field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hρ
  exact (response_rescaled μ hρ (by unfold δ; field_simp; ring : ρ = α * δ α ρ - 1)).symm

/-- A lower bound on the derivative at the right endpoint controls all
secants in the interval, because the kernel is quadratic in y. -/
theorem strict_increase {L : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (hr : 0 < R μ κ s d ρ)
    (hl : 1 < ((1 - ε μ κ s d) * b μ κ s * (1 - y s L - y s L) - ε μ κ s d) *
      R μ κ s d ρ) :
    StrictMonoOn (K μ κ s d ρ) (Set.Icc (0:ℝ) L) := by
  intro z hz x hx hzx
  have he : 0 < 1 - ε μ κ s d := sub_pos.mpr ((div_lt_one (hd.trans hp)).mpr hp)
  have hy := y_lt hs hz.1 hzx
  have hxL : y s x ≤ y s L := by
    rcases hx.2.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (y_lt hs hx.1 hlt).le
  have hby := b_bounds μ hκ hs (below_kappa μ hκ hs (hd.trans hp))
  have hb := hby.1.trans_le hby.2.1
  have hcoef : 1 < ((1 - ε μ κ s d) * b μ κ s * (1 - y s z - y s x) - ε μ κ s d) *
      R μ κ s d ρ :=
    hl.trans_le (mul_le_mul_of_nonneg_right
      (sub_le_sub
        (mul_le_mul_of_nonneg_left (by linarith only [hy, hxL]) (mul_pos he hb).le) (le_refl _)) hr.le)
  unfold K
  apply (div_lt_div_iff_of_pos_right he).mpr
  linarith only [mul_lt_mul_of_pos_right hcoef (sub_pos.mpr hy)]

/-- High-noise limit of the endpoint criterion, including moving endpoints. -/
theorem noiseScale_endpoint (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τ) (hτ' : τ < 1)
    {L : ℝ → ℝ} {q : ℝ}
    (hy : Tendsto (fun ρ => y (noiseScale μ κ α τ ρ) (L ρ)) atTop (𝓝 q)) :
    Tendsto (fun ρ =>
      ((1 - ε μ κ (noiseScale μ κ α τ ρ) (δ α ρ)) * b μ κ (noiseScale μ κ α τ ρ) *
          (1 - y (noiseScale μ κ α τ ρ) (L ρ) - y (noiseScale μ κ α τ ρ) (L ρ)) -
        ε μ κ (noiseScale μ κ α τ ρ) (δ α ρ)) *
        R μ κ (noiseScale μ κ α τ ρ) (δ α ρ) ρ) atTop
      (𝓝 (((1 - τ) * (1 - q - q) - τ) * (α - 1))) := by
  obtain ⟨he, hb⟩ := noiseScale_epsilon_b μ hκ hα hτ hτ'
  have hr := noiseScale_response μ hκ hα hτ hτ'
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [mul_one] using ((((hc.sub he).mul hb).mul ((hc.sub hy).sub hy)).sub he).mul hr

/-- At fixed positive κ, once τ lies strictly below the long-context
threshold, every bounded spectral interval eventually exhibits reversal. -/
theorem high_noise (hκ : 0 < κ) (hα : 2 < α) (hτ : 0 < τ)
    (hτ' : τ < (α - 2) / (2 * (α - 1))) (L : ℝ) :
    ∀ᶠ ρ : ℝ in atTop, ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧
      ratio μ κ s (δ α ρ) = τ ∧
      StrictMonoOn (K μ κ s (δ α ρ) ρ) (Set.Icc (0:ℝ) L) := by
  have ha : 0 < α := by linarith
  have hα' : 0 < α - 1 := by linarith
  have hw := (lt_div_iff₀ (by positivity : 0 < 2 * (α - 1))).mp hτ'
  have ht : τ < 1 := by
    exact hτ'.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hs := (noiseScale_limits μ hκ ha hτ ht).2
  have hL : Tendsto (fun ρ => noiseScale μ κ α τ ρ + L) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (u - L))] with ρ hρ
    linarith only [hρ]
  have hy : Tendsto (fun ρ => y (noiseScale μ κ α τ ρ) L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hend := noiseScale_endpoint μ hκ ha hτ ht (L := fun _ => L) hy
  have hlim : 1 < ((1 - τ) * (1 - 0 - 0) - τ) * (α - 1) := by linarith only [hw]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hend.eventually_const_lt hlim,
    (noiseScale_response μ hκ ha hτ ht).eventually_const_lt hα'] with ρ hρ hcoef hr
  obtain ⟨hs₀, hp, he⟩ := noiseScale_spec μ hκ ha hτ ht hρ
  have hd : 0 < δ α ρ := by unfold δ; positivity
  refine ⟨noiseScale μ κ α τ ρ,
    ⟨hs₀, hp, he, strict_increase μ hκ hs₀ hd hp hr hcoef⟩, ?_⟩
  rintro t ⟨ht₀, htp, hte, _⟩
  exact (unique_scale μ hκ hd hτ ht).unique ⟨ht₀, htp, hte⟩ ⟨hs₀, hp, he⟩

end ICLShort
