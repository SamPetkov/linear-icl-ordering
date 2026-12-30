import Alignment.BorelShort
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid

/-! The scalar equation has a unique admissible solution at all finite ratios. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel

variable {L : ℝ} (μ : Law L) {κ τ s t d ρ α : ℝ}

theorem y_deriv {x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    HasStrictDerivAt (fun r : ℝ => y r x) ((y s x ^ 2 - y s x) / s) s := by
  have hx' := add_pos_of_pos_of_nonneg hs hx
  have hd := (hasStrictDerivAt_const s x).fun_div ((hasStrictDerivAt_id s).add_const x) hx'.ne'
  convert hd using 1
  · rfl
  unfold y
  change _ = (0 * (s + x) - x * 1) / (s + x)^2
  field_simp
  ring

theorem h_hasDerivAt (hs : 0 < s) : HasDerivAt (h μ) ((h₂ μ s - h μ s) / s) s := by
  have hp := half_pos hs
  have hb : ∀ᵐ x ∂μ.dist, ∀ r ∈ Ioi (s/2), ‖(y r x ^ 2 - y r x) / r‖ ≤ 1 / (s/2) := by
    filter_upwards [μ.support] with x hx
    intro r hr
    have hr' := hp.trans hr
    obtain ⟨hl,hu⟩ := y_bounds hr' hx.1
    have hy : y r x ^ 2 ≤ y r x := by rw [pow_two]; exact mul_le_of_le_one_right hl hu.le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonpos (sub_nonpos.mpr hy), abs_of_pos hr']
    exact (div_le_div_of_nonneg_right (by linarith only [hu,sq_nonneg (y r x)] :
      -(y r x ^ 2 - y r x) ≤ 1) hr'.le).trans (div_le_div_of_nonneg_left zero_le_one hp hr.le)
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.dist)
    (F := y) (F' := fun r x => (y r x ^ 2 - y r x) / r) (bound := fun _ => 1 / (s/2))
    (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun r => (meas_y r).aestronglyMeasurable)
    (int_y μ hs) ((((meas_y s).pow_const (2:ℕ)).sub (meas_y s)).div
      (measurable_const (a:=s))).aestronglyMeasurable
    hb (integrable_const _) (μ.support.mono fun _ hx r hr =>
      (y_deriv (hp.trans hr) hx.1).hasDerivAt)).2
  rw [integral_div, integral_sub (int_y₂ μ hs) (int_y μ hs)] at he
  exact he

theorem h₂_continuousAt (hs : 0 < s) : ContinuousAt (h₂ μ) s := by
  refine continuousAt_of_dominated (μ := μ.dist) (F := fun r x => y r x ^ 2)
    (bound := fun _ => 1)
    (Eventually.of_forall fun r => ((meas_y r).pow_const (2:ℕ)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [Ioi_mem_nhds hs] with r hr
    filter_upwards [μ.support] with x hx
    obtain ⟨hl,hu⟩ := y_bounds hr hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact (mul_le_of_le_one_right hl hu.le).trans hu.le
  · filter_upwards [μ.support] with x hx
    exact (y_deriv hs hx.1).hasDerivAt.continuousAt.pow 2

theorem h_deriv (hs : 0 < s) : HasStrictDerivAt (h μ) ((h₂ μ s - h μ s) / s) s := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun r => (h₂ μ r - h μ r) / r)
    ?_ (((h₂_continuousAt μ hs).sub (h_hasDerivAt μ hs).continuousAt).div
      continuousAt_id hs.ne')
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact h_hasDerivAt μ hr

theorem continuous_h {l r : ℝ} (hl : 0 < l) : ContinuousOn (h μ) (Set.Icc l r) := by
  intro s hs
  exact (h_hasDerivAt μ (hl.trans_le hs.1)).continuousAt.continuousWithinAt

theorem continuous_sigma {l r : ℝ} (hl : 0 < l) : ContinuousOn (σ μ κ) (Set.Icc l r) :=
  continuousOn_id.mul (continuousOn_const.sub ((continuous_h μ hl).div_const κ))

theorem below_kappa (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) : h μ s < κ := by
  exact (div_lt_one hκ).mp (sub_pos.mp (pos_of_mul_pos_right hp hs.le))

theorem sigma_mono (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) (hst : s < t) :
    σ μ κ s < σ μ κ t ∧ h μ t ≤ h μ s := by
  have hh : h μ t ≤ h μ s := by
    apply integral_mono_ae (int_y μ (hs.trans hst)) (int_y μ hs)
    filter_upwards [μ.support] with x hx
    exact div_le_div_of_nonneg_left hx.1 (add_pos_of_pos_of_nonneg hs hx.1)
      (add_le_add_left hst.le _)
  have ha := pos_of_mul_pos_right hp hs.le
  exact ⟨(mul_lt_mul_of_pos_right hst ha).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hh hκ.le) 1)
      (hs.trans hst).le), hh⟩

theorem ratio_strict (hκ : 0 < κ) (hd : 0 < d) (hs : 0 < s) (hp : d < σ μ κ s) (hst : s < t) :
    ratio μ κ t d < ratio μ κ s d := by
  obtain ⟨hσ, hh⟩ := sigma_mono μ hκ hs (hd.trans hp) hst
  have h1 := (moments μ hs).2.2.1
  have hv : 0 < 1 - ε μ κ s d := sub_pos.mpr ((div_lt_one (hd.trans hp)).mpr hp)
  have hv' : 1 - ε μ κ s d < 1 - ε μ κ t d :=
    sub_lt_sub_left (div_lt_div_of_pos_left hd (hd.trans hp) hσ) 1
  apply sub_lt_sub_left
  exact (mul_lt_mul_of_pos_right hv' (sub_pos.mpr h1)).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) (hv.trans hv').le)

theorem high_end (hκ : 0 < κ) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ r : ℝ, d < r ∧ d < σ μ κ r ∧ ratio μ κ r d ≤ τ := by
  let r := 1/κ + 2*(d+1)/τ
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨h0, hh, _, hh'⟩ := moments μ hr
  have hlow : 2*(d+1)/τ ≤ σ μ κ r := by
    have hab := div_le_div_of_nonneg_right hh' hκ.le
    rw [mul_div_assoc] at hab
    unfold σ
    linarith only [hab, show r = 1/κ + 2*(d+1)/τ from rfl]
  have hhigh : σ μ κ r ≤ r :=
    mul_le_of_le_one_right hr.le (sub_le_self _ (div_nonneg (h0.trans hh) hκ.le))
  have hp : d < σ μ κ r := by
    apply lt_of_lt_of_le _ hlow
    apply (lt_div_iff₀ hτ).mpr
    linarith only [mul_lt_mul_of_pos_left hτ' hd, hd]
  refine ⟨r, hp.trans_le hhigh, hp, ?_⟩
  have hmul := (div_le_iff₀ hτ).mp hlow
  have he : ε μ κ r d ≤ τ / 2 :=
    (div_le_iff₀ (hd.trans hp)).mpr (by linarith)
  have he0 : 0 < ε μ κ r d := div_pos hd (hd.trans hp)
  have hm : h μ r ≤ τ / 2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh', mul_le_mul_of_nonneg_right hhigh hτ.le, hmul, hd]
  unfold ratio
  linarith only [he, hm, mul_nonneg he0.le (h0.trans hh)]

theorem unique_scale (hκ : 0 < κ) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃! s : ℝ, 0 < s ∧ d < σ μ κ s ∧ ratio μ κ s d = τ := by
  obtain ⟨r, hr, hp, hu⟩ := high_end μ hκ hd hτ hτ'
  obtain ⟨h0, hh, _, _⟩ := moments μ hd
  have hlo : σ μ κ d ≤ d :=
    mul_le_of_le_one_right hd.le (sub_le_self _ (div_nonneg (h0.trans hh) hκ.le))
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc hr.le
    (continuous_sigma μ hd) ⟨hlo, hp.le⟩
  have hl0 := hd.trans_le hl.1
  have hlp : 0 < σ μ κ l := he.symm ▸ hd
  have hc : ContinuousOn (fun s => ratio μ κ s d) (Set.Icc l r) := by
    have hc' : ContinuousOn (fun s => ε μ κ s d) (Set.Icc l r) := by
      refine continuousOn_const.div (continuous_sigma μ hl0) ?_
      intro s hs
      rcases hs.1.eq_or_lt with heq | hlt
      · exact heq ▸ hlp.ne'
      · exact (hlp.trans (sigma_mono μ hκ hl0 hlp hlt).1).ne'
    exact continuousOn_const.sub ((continuousOn_const.sub hc').mul (continuousOn_const.sub (continuous_h μ hl0)))
  have hlo' : ratio μ κ l d = 1 := by
    unfold ratio ε
    rw [he, div_self hd.ne', sub_self, zero_mul, sub_zero]
  have hl' : τ ≤ ratio μ κ l d := by rw [hlo']; exact hτ'.le
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hl.2 hc ⟨hu, hl'⟩
  change ratio μ κ s d = τ at hs'
  have hs0 := hl0.trans_le hs.1
  have hs1 : l < s := hs.1.lt_of_ne (by intro eq; rw [← eq, hlo'] at hs'; linarith)
  have hsp := he.symm.trans_lt (sigma_mono μ hκ hl0 hlp hs1).1
  refine ⟨s, ⟨hs0, hsp, hs'⟩, ?_⟩
  rintro t ⟨ht0, htp, ht'⟩
  rcases lt_trichotomy t s with hlt | heq | hgt
  · exact False.elim ((ratio_strict μ hκ hd ht0 htp hlt).ne (hs'.trans ht'.symm))
  · exact heq
  · exact False.elim ((ratio_strict μ hκ hd hs0 hsp hgt).ne (ht'.trans hs'.symm))

theorem all_short_ratios (hκ : 0 < κ) (hα : 0 < α) (hα' : α ≤ 2) (hρ : 0 ≤ ρ)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
      StrictAntiOn (K μ κ s (δ α ρ) ρ) (Set.Ici (0:ℝ)) := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  obtain ⟨s, ⟨hs, hp, he⟩, hu⟩ := unique_scale μ hκ hd hτ hτ'
  exact ⟨s, ⟨hs, hp, he, short_context μ hκ hα hα' hρ hs (below_kappa μ hκ hs (hd.trans hp)) hp⟩,
    fun _ h => hu _ ⟨h.1, h.2.1, h.2.2.1⟩⟩

end ICLBorel
