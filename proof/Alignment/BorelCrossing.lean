import Alignment.BorelSmall
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Error control for the local splitting of a pair of eigenvalues. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L u : ℝ}

def critical (α : ℝ) : ℝ := (α+2)/(α-2)
def star (κ d : ℝ) : ℝ :=
  (second μ 0 + (1-d)*(d+1/(2*κ))) / (1+d)
def secondMixed (u : ℝ) : ℝ :=
  ∫ x, x * frac u x ∂μ.dist
def bSlope (κ u : ℝ) : ℝ :=
  (u * second μ u - first μ u) / (κ - u^2 * second μ u)
def denSlope (κ d u : ℝ) : ℝ :=
  -d * first μ u - secondMixed μ u +
  (bSlope μ κ u - (first μ u / κ + d) * B μ κ u) * first μ u -
  (A μ κ u - u * d) * B μ κ u * second μ u
def pairSlope (κ d x z u : ℝ) : ℝ :=
  bSlope μ κ u - d / A μ κ u * B μ κ u -
  V μ κ d u * B μ κ u * (x/(1+u*x) + z/(1+u*z)) - d / A μ κ u
def correction (κ d ρ x z u : ℝ) : ℝ :=
  2*d*first μ u + (ρ + d*(2*(u*first μ u)-1)) * pairSlope μ κ d x z u -
    denSlope μ κ d u
def factor (κ α x z : ℝ) (p : ℝ × ℝ) : ℝ :=
  -correction μ κ (δ α p.2) p.2 x z p.1 /
    (T μ κ (δ α p.2) p.1 * (1-2/α))

/-- A common C¹ criterion for the three rational spectral averages. The
bounds are uniform throughout the open half-line u > -1/(2J). -/
theorem average_smooth {F G : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u, Measurable (F u)) (hg : ∀ u, Measurable (G u))
    (hpt : ∀ u : ℝ, -(1/(2*J)) < u → ∀ x : ℝ, 0 ≤ x → x ≤ J →
      ‖F u x‖ ≤ a ∧ ‖G u x‖ ≤ b ∧
      HasDerivAt (fun r => F r x) (G u x) u ∧ ContinuousAt (fun r => G r x) u) :
    ContDiffAt ℝ 1 (fun u => ∫ x, F u x ∂μ.dist) 0 := by
  let U := Ioi (-(1/(2*J)))
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  have h0 : U ∈ 𝓝 (0:ℝ) := Ioi_mem_nhds (neg_lt_zero.mpr (by positivity))
  have ho : IsOpen U := isOpen_Ioi
  have hd (u : ℝ) (hu : u ∈ U) :
      HasDerivAt (fun r => ∫ x, F r x ∂μ.dist) (∫ x, G u x ∂μ.dist) u := by
    have hi : Integrable (F u) μ.dist := by
      apply (integrable_const a).mono' (hf u).aestronglyMeasurable
      filter_upwards [μ.support] with x hx
      exact (hpt u hu x hx.1 hx.2).1
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.dist)
      (F := F) (F' := G) (bound := fun _ => b) (ho.mem_nhds hu)
      (Eventually.of_forall fun r => (hf r).aestronglyMeasurable)
      hi (hg u).aestronglyMeasurable
      (μ.support.mono fun x hx r hr => (hpt r hr x hx.1 hx.2).2.1)
      (integrable_const _) (μ.support.mono fun x hx r hr => (hpt r hr x hx.1 hx.2).2.2.1)).2
  have hc : ContinuousOn (fun u => ∫ x, G u x ∂μ.dist) U := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_of_dominated (μ := μ.dist) (F := G) (bound := fun _ => b)
      (Eventually.of_forall fun r => (hg r).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [ho.mem_nhds hu] with r hr
      filter_upwards [μ.support] with x hx
      exact (hpt r hr x hx.1 hx.2).2.1
    · filter_upwards [μ.support] with x hx
      exact (hpt u hu x hx.1 hx.2).2.2.2
  apply ContDiffOn.contDiffAt _ h0
  rw [contDiffOn_one_iff_derivWithin ho.uniqueDiffOn]
  refine ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, hc.congr ?_⟩
  intro u hu
  exact (hd u hu).hasDerivWithinAt.derivWithin (ho.uniqueDiffOn _ hu)

theorem first_smooth : ContDiffAt ℝ 1 (first μ) 0 := by
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  refine average_smooth μ (F := frac) (G := fun u x => -(frac u x)^2)
    (a := 2*J) (b := (2*J)^2) frac_meas (fun u => ((frac_meas u).pow_const (2:ℕ)).neg) ?_
  intro u hu x hx hx'
  obtain ⟨hp, hl, hh⟩ := frac_bound hJ hu hx hx'
  have hd := frac_deriv hp
  refine ⟨?_, ?_, hd, (hd.continuousAt.pow 2).neg⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg hl]
    exact hh
  · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hl hh 2

theorem second_smooth : ContDiffAt ℝ 1 (second μ) 0 := by
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  refine average_smooth μ (F := fun u x => frac u x ^ 2)
    (G := fun u x => -(2 * (frac u x)^3)) (a := (2*J)^2) (b := 2*(2*J)^3)
    (fun u => (frac_meas u).pow_const (2:ℕ))
    (fun u => (measurable_const.mul ((frac_meas u).pow_const (3:ℕ))).neg) ?_
  intro u hu x hx hx'
  obtain ⟨hp, hl, hh⟩ := frac_bound hJ hu hx hx'
  have hd := frac_deriv hp
  refine ⟨?_, ?_, ?_, (continuousAt_const.mul (hd.continuousAt.pow 3)).neg⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hl hh 2
  · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*(frac u x)^3)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hh 3) (by norm_num)
  · convert hd.pow 2 using 1
    norm_num
    ring

theorem mixed_smooth : ContDiffAt ℝ 1 (secondMixed μ) 0 := by
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  refine average_smooth μ (F := fun u x => x * frac u x)
    (G := fun u x => x * (-(frac u x)^2)) (a := J*(2*J)) (b := J*(2*J)^2)
    (fun u => measurable_id'.mul (frac_meas u))
    (fun u => measurable_id'.mul ((frac_meas u).pow_const (2:ℕ)).neg) ?_
  intro u hu x hx hx'
  obtain ⟨hp, hl, hh⟩ := frac_bound hJ hu hx hx'
  have hd := frac_deriv hp
  refine ⟨?_, ?_, hd.const_mul x, continuousAt_const.mul (hd.continuousAt.pow 2).neg⟩
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hl]
    exact mul_le_mul hx' hh hl hJ.le
  · rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx,
        abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hx' (pow_le_pow_left₀ hl hh 2) (sq_nonneg _) hJ.le

theorem first_split (hu : 0 ≤ u) : first μ u = 1 - u * secondMixed μ u := by
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  have hu' : -(1/(2*J)) < u := lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) hu
  have hi : Integrable (fun x => x * frac u x) μ.dist := by
    apply (integrable_const (J*(2*J))).mono' (measurable_id'.mul (frac_meas u)).aestronglyMeasurable
    filter_upwards [μ.support] with x hx
    obtain ⟨_, hl, hh⟩ := frac_bound hJ hu' hx.1 hx.2
    change ‖x * frac u x‖ ≤ J * (2*J)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hl]
    exact mul_le_mul hx.2 hh hl hJ.le
  unfold first secondMixed
  conv_rhs => lhs; rw [← μ.mean]
  rw [← integral_const_mul, ← integral_sub (int_x μ) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards [μ.support] with x hx
  have hx0 := hx.1
  have hp : 0 < 1 + u*x := by positivity
  unfold frac
  field_simp
  ring

theorem b_split (hb : κ - u^2 * second μ u ≠ 0) : B μ κ u = 1 + u * bSlope μ κ u := by
  unfold B bSlope
  field_simp
  ring

theorem den_split (hu : 0 ≤ u) (hb : κ - u^2 * second μ u ≠ 0) :
    D μ κ d u = 1 + d + u * denSlope μ κ d u := by
  have hb' : (A μ κ u - u*d) * B μ κ u =
      1 + u * (bSlope μ κ u - (first μ u/κ+d)*B μ κ u) := by
    unfold A
    rw [b_split μ hb]
    ring
  unfold D denSlope
  rw [hb', first_split μ hu]
  ring

theorem y_inv (hs : 0 < s) (hx : 0 ≤ x) :
    y s x = s⁻¹ * (x/(1+s⁻¹*x)) := by
  have hp : 0 < 1 + s⁻¹ * x := by positivity
  have hp' : 0 < s + x := by positivity
  unfold y
  field_simp

theorem pair_split (hs : 0 < s) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hb : κ - s⁻¹ ^ 2 * second μ s⁻¹ ≠ 0) :
    (1-ε μ κ s d) * b μ κ s * (1-y s x-y s z) - ε μ κ s d =
      1+s⁻¹ * pairSlope μ κ d x z s⁻¹ := by
  rw [← E_at_inv μ hs, ← B_at_inv μ hs, y_inv hs hx, y_inv hs hz,
    pairSlope, V, E, b_split μ hb]
  ring

theorem crossing_equation_iff (hk : 0 < κ) (hd : 0 < d) (hs : 0 < s) (hσ : d < σ μ κ s)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hne : x ≠ z)
    : K μ κ s d ρ x = K μ κ s d ρ z ↔
    ρ-1-2*d + s⁻¹ * correction μ κ d ρ x z s⁻¹ = 0 := by
  have ha := below_kappa μ hk hs (hd.trans hσ)
  obtain ⟨hb,hb',_⟩ := b_bounds μ hk hs ha
  obtain ⟨_,hh,hh',_⟩ := moments μ hs
  have hD : 0 < den μ κ s d := add_pos_of_pos_of_nonneg
    (mul_pos hd (sub_pos.mpr hh'))
    (mul_nonneg (mul_pos (sub_pos.mpr hσ) (hb.trans_le hb')).le (sub_nonneg.mpr hh))
  have hv := (scale_lower μ hk hd hs hσ).2
  have hy : y s x - y s z ≠ 0 := by
    rcases hne.lt_or_gt with h|h
    · exact (sub_neg.mpr (y_lt hs hx h)).ne
    · exact (sub_pos.mpr (y_lt hs hz h)).ne'
  have hcost : K μ κ s d ρ x = K μ κ s d ρ z ↔ R μ κ s d ρ *
      ((1-ε μ κ s d) * b μ κ s * (1-y s x-y s z)-ε μ κ s d) = 1 := by
    unfold K
    rw [div_left_inj₀ hv.ne']
    constructor
    · intro he
      apply sub_eq_zero.mp
      apply (mul_eq_zero_iff_left hy).mp
      linarith only [he]
    · intro he
      have hh0 : (y s x - y s z) * (R μ κ s d ρ *
          ((1-ε μ κ s d) * b μ κ s * (1-y s x-y s z)-ε μ κ s d)-1) = 0 := by
        rw [he, sub_self, mul_zero]
      linarith only [hh0]
  rw [hcost, R, div_mul_eq_mul_div, div_eq_iff hD.ne', one_mul]
  have hb'' : κ - s⁻¹ ^ 2 * second μ s⁻¹ ≠ 0 := by
    rw [second_at_inv μ hs]
    exact (sub_pos.mpr (hh.trans_lt ha)).ne'
  rw [pair_split μ hs hx hz hb'', ← D_at_inv μ hs, den_split μ (by positivity) hb'',
    ← first_at_inv μ hs]
  unfold correction
  constructor <;> intro he <;> linarith only [he]

theorem critical_noise (ha : 2 < α) : δ α (critical α) = 2/(α-2) := by
  unfold δ critical
  have hp : 0 < α := by linarith
  have hp' : 0 < α-2 := by linarith
  field_simp
  ring

theorem critical_eq (ha : 2 < α) : critical α = 1 + 2*(2/(α-2)) := by
  unfold critical
  have hp' : 0 < α-2 := by linarith
  field_simp
  ring

theorem factor_zero (hk : 0 < κ) (ha : 2 < α) (x z : ℝ) :
    factor μ κ α x z (0,critical α) =
      (x+z-2*star μ κ (2/(α-2))) / (1-2/α) := by
  have hM : secondMixed μ 0 = second μ 0 := by simp [secondMixed, second, frac, pow_two]
  have hg : 0 < 1-2/α := sub_pos.mpr ((div_lt_one (by linarith : 0 < α)).mpr ha)
  have he : 0 < 1 + 2/(α-2) := by
    have : 0 < α-2 := by linarith
    positivity
  simp only [factor, critical_noise ha, correction, pairSlope, denSlope, bSlope,
    hM, V_zero, B_zero μ hk, first_zero, A_zero, T_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero, add_zero, div_one, one_mul, mul_one, star]
  rw [critical_eq ha]
  field_simp
  ring

theorem factor_smooth (hk : 0 < κ) (ha : 2 < α) (x z : ℝ) :
    ContDiffAt ℝ 1 (factor μ κ α x z) (0,critical α) := by
  have hf : ContDiffAt ℝ 1 (first μ) 0 := first_smooth μ
  have hs : ContDiffAt ℝ 1 (second μ) 0 := second_smooth μ
  have hm : ContDiffAt ℝ 1 (secondMixed μ) 0 := mixed_smooth μ
  have hA : ContDiffAt ℝ 1 (A μ κ) 0 := by unfold A; fun_prop
  have hB : ContDiffAt ℝ 1 (B μ κ) 0 := by
    unfold B
    fun_prop (disch := simp [hk.ne'])
  have hw : ContDiffAt ℝ 1 (bSlope μ κ) 0 := by
    unfold bSlope
    fun_prop (disch := simp [hk.ne'])
  have hg : 0 < 1-2/α := sub_pos.mpr ((div_lt_one (by linarith : 0 < α)).mpr ha)
  have hden : 0 < 1 + 2/(α-2) := by
    have : 0 < α-2 := by linarith
    positivity
  have ht : T μ κ (δ α (critical α)) 0 * (1-2/α) ≠ 0 := by
    rw [T_zero, critical_noise ha]
    exact (mul_pos hden hg).ne'
  unfold factor
  refine ContDiffAt.div
    (f:=fun p : ℝ × ℝ => -correction μ κ (δ α p.2) p.2 x z p.1)
    (g:=fun p : ℝ × ℝ => T μ κ (δ α p.2) p.1 * (1-2/α)) ?_ ?_ ht
  · unfold correction denSlope pairSlope V E δ
    fun_prop (disch := simp [A_zero])
  · unfold T δ
    fun_prop (disch := simp [A_zero])
end ICLBorel.Small


open Filter
open scoped Topology
namespace ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L u : ℝ}

/-- The fixed point p = a + t • W p has a unique local branch.
Subtracting the linear term in t makes the derivative the identity. -/
theorem local_branch {W : (ℝ × ℝ) → ℝ × ℝ} {a : ℝ × ℝ}
    (hw : ContDiffAt ℝ 1 W a) :
    ∃ β : ℝ → ℝ × ℝ, β 0 = a ∧ DifferentiableAt ℝ β 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, β t = a + t • W (β t)) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0,a), q.2 = a + q.1 • W q.2 → q.2 = β q.1) := by
  let b : ℝ × ℝ × ℝ := (0,a)
  let F : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun q => (0,W q.2 - W a)
  let G : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun q => q - q.1 • F q
  let e := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ)
  let Y : ℝ → ℝ × ℝ × ℝ := fun t => (t,a + t • W a)
  have hf : ContDiffAt ℝ 1 F b := by
    unfold F b
    fun_prop
  have hd : HasStrictFDerivAt G (e : _ →L[ℝ] _) b := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℝ) b).sub
      ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := b)).smul
        (hf.hasStrictFDerivAt_fderiv one_ne_zero))
    have hz : F b = 0 := by simp [F,b]
    have hb : b.1 = 0 := rfl
    simp only [hb,hz,zero_smul,ContinuousLinearMap.smulRight_zero,add_zero,sub_zero] at h
    exact h
  let J := hd.localInverse G e b
  have he : Y 0 = G b := by simp [Y,b,G]
  have hy : DifferentiableAt ℝ Y 0 := by unfold Y; fun_prop
  have hj : DifferentiableAt ℝ J (Y 0) := by
    rw [he]
    exact hd.to_localInverse.hasFDerivAt.differentiableAt
  have hβ : DifferentiableAt ℝ (fun t => (J (Y t)).2) 0 :=
    (hj.comp 0 hy).snd
  refine ⟨fun t => (J (Y t)).2, ?_, hβ, ?_, ?_⟩
  · change (J (Y 0)).2 = a
    rw [he, show J (G b) = b from hd.localInverse_apply_image]
  · have ht : Tendsto Y (𝓝 0) (𝓝 (G b)) := he ▸ hy.continuousAt
    filter_upwards [ht.eventually hd.eventually_right_inverse] with t ht'
    change G (J (Y t)) = Y t at ht'
    have h₁ : (J (Y t)).1 = t := by simpa [G,F,Y] using congrArg Prod.fst ht'
    have h₂ : (J (Y t)).2 - (J (Y t)).1 • (W (J (Y t)).2 - W a) = a + t • W a :=
      congrArg Prod.snd ht'
    rw [h₁, smul_sub, sub_sub_eq_add_sub] at h₂
    rw [sub_eq_iff_eq_add, add_right_comm a] at h₂
    exact add_right_cancel h₂
  · filter_upwards [hd.eventually_left_inverse] with q hq h
    have heq : G q = Y q.1 := by
      apply Prod.ext
      · simp [G,F,Y]
      · change q.2 - q.1 • (W q.2 - W a) = a + q.1 • W a
        rw [smul_sub, sub_sub_eq_add_sub, sub_eq_iff_eq_add, add_right_comm, ← h]
    change J (G q) = q at hq
    rw [heq] at hq
    exact (congrArg Prod.snd hq).symm
end ICLBorel.Small

namespace ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L u : ℝ}

def timeScale (κ α : ℝ) (p : ℝ × ℝ) : ℝ := T μ κ (δ α p.2) p.1
def margin (κ α : ℝ) (p : ℝ × ℝ) : ℝ := A μ κ p.1 - p.1 * δ α p.2
def field (κ α x z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((timeScale μ κ α p)⁻¹, factor μ κ α x z p)

theorem scales_smooth (ha : 2 < α) :
    ContDiffAt ℝ 1 (timeScale μ κ α) (0,critical α) ∧
    ContDiffAt ℝ 1 (margin μ κ α) (0,critical α) ∧
    0 < timeScale μ κ α (0,critical α) ∧ 0 < margin μ κ α (0,critical α) := by
  have hf : ContDiffAt ℝ 1 (first μ) 0 := first_smooth μ
  have hA : ContDiffAt ℝ 1 (A μ κ) 0 := by unfold A; fun_prop
  have hα : 0 < α := by linarith
  have ha' : 0 < α-2 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold timeScale T δ
    fun_prop (disch := simp [A_zero])
  · unfold margin δ
    fun_prop (disch := simp [hα.ne'])
  · simp only [timeScale,T_zero,critical_noise ha]
    positivity
  · simp [margin,A_zero]

theorem field_smooth (hk : 0 < κ) (ha : 2 < α) (x z : ℝ) :
    ContDiffAt ℝ 1 (field μ κ α x z) (0,critical α) := by
  obtain ⟨ht,_,hp,_⟩ := scales_smooth μ (κ:=κ) ha
  exact (ht.inv hp.ne').prodMk (factor_smooth μ hk ha x z)

theorem noise_eq (ha : 2 < α) (ρ : ℝ) :
    ρ-1-2*δ α ρ = (ρ-critical α)*(1-2/α) := by
  have hα : 0 < α := by linarith
  have ha' : 0 < α-2 := by linarith
  unfold δ critical
  field_simp
  ring

theorem crossing_fixed_iff (hk : 0 < κ) (ha : 2 < α) (hr : 0 ≤ ρ)
    (hs : 0 < s) (hσ : δ α ρ < σ μ κ s)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hne : x ≠ z) :
    ((s⁻¹,ρ) = (0,critical α) + τ • field μ κ α x z (s⁻¹,ρ)) ↔
      (ratio μ κ s (δ α ρ) = τ ∧ K μ κ s (δ α ρ) ρ x = K μ κ s (δ α ρ) ρ z) := by
  have hα : 0 < α := by linarith
  have hg : 0 < 1-2/α := sub_pos.mpr ((div_lt_one hα).mpr ha)
  have hd : 0 < δ α ρ := by unfold δ; positivity
  have ht := lt_of_lt_of_le (mul_pos hd (inv_pos.mpr hs))
    (scale_lower μ hk hd hs hσ).1
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, field, timeScale, factor, T_at_inv μ hs, smul_eq_mul, zero_add]
  rw [← div_eq_mul_inv, eq_div_iff (mul_pos hs ht).ne',
    ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, crossing_equation_iff μ hk hd hs hσ hx hz hne,
    noise_eq ha]
  refine and_congr_right fun he => ?_
  rw [← he, ← sub_eq_iff_eq_add', ← mul_div_assoc, eq_div_iff (by positivity)]
  have heq : s * ratio μ κ s (δ α ρ) * ((ρ-critical α)*(1-2/α) +
      s⁻¹ * correction μ κ (δ α ρ) ρ x z s⁻¹) =
      (ρ-critical α)*(s*ratio μ κ s (δ α ρ)*(1-2/α)) -
      ratio μ κ s (δ α ρ) * -correction μ κ (δ α ρ) ρ x z s⁻¹ := by
    field_simp
    ring
  rw [← sub_eq_zero, ← heq, mul_eq_zero_iff_left (mul_pos hs ht).ne']
end ICLBorel.Small

namespace ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L u : ℝ}

theorem chart (hk : 0 < κ) (ha : 2 < α) (x z : ℝ) :
    ∃ C R t₀ : ℝ, 0 < C ∧ 0 < R ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ 0 < margin μ κ α p ∧ |p.2 - critical α| < R ∧
        p = (0,critical α) + t • field μ κ α x z p ∧
        |p.2 - critical α - t * factor μ κ α x z (0,critical α)| ≤ C * t^2 ∧
        ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ t*α → |q.2 - critical α| < R →
          q = (0,critical α) + t • field μ κ α x z q → q = p := by
  obtain ⟨β,hβ,hd,he,huniq⟩ := local_branch (field_smooth μ hk ha x z)
  have hc := hd.continuousAt
  have ha0 : 0 < α := by linarith
  obtain ⟨R,hR,hu⟩ := Metric.eventually_nhds_iff.mp huniq
  obtain ⟨ht,hm,ht0,hm0⟩ := scales_smooth μ (κ:=κ) ha
  have hv := (factor_smooth μ hk ha x z).differentiableAt one_ne_zero
  rw [← hβ] at hv ht hm ht0 hm0
  obtain ⟨C,hC⟩ := (hv.comp 0 hd).isBigO_sub.bound
  have hr : 0 < (β 0).2 := by
    rw [hβ]
    change 0 < critical α
    unfold critical
    exact div_pos (by linarith) (by linarith)
  have h₁ := (ht.continuousAt.comp hc).eventually (lt_mem_nhds ht0)
  have h₂ := (hm.continuousAt.comp hc).eventually (lt_mem_nhds hm0)
  have h₃ := hc.snd.eventually (lt_mem_nhds hr)
  have h₄ := hc.snd.eventually (Metric.ball_mem_nhds _ hR)
  obtain ⟨r, hr', hr''⟩ := Metric.eventually_nhds_iff.mp
    (he.and (hC.and (h₁.and (h₂.and (h₃.and h₄)))))
  refine ⟨|C|+1,R,min 1 (min r (min R (R/α))),by positivity,hR,by positivity,min_le_left _ _,?_⟩
  intro t tpos tlt
  obtain ⟨_,htr,htR,htR'⟩ := (show t < 1 ∧ t < r ∧ t < R ∧ t < R/α by
    simpa only [lt_min_iff] using tlt)
  obtain ⟨heq,hb,htp,hmp,hrp,hbp⟩ := hr'' (y:=t)
    (by rwa [Real.dist_eq,sub_zero,abs_of_pos tpos])
  have he₁ : (β t).1 = t * (timeScale μ κ α (β t))⁻¹ := by
    simpa [field] using congrArg Prod.fst heq
  have he₂ : (β t).2 = critical α + t * factor μ κ α x z (β t) :=
    congrArg Prod.snd heq
  refine ⟨β t, by rw [he₁]; exact mul_pos tpos (inv_pos.mpr htp), hrp, hmp, ?_, heq, ?_, ?_⟩
  · simpa only [Metric.mem_ball, Real.dist_eq, hβ] using hbp
  · simp only [Function.comp_apply, Real.norm_eq_abs, sub_zero, abs_of_pos tpos, hβ] at hb
    rw [he₂, add_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos tpos]
    refine le_trans (mul_le_mul_of_nonneg_left hb tpos.le) ?_
    rw [show t * (C*t) = C*t^2 by ring]
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (sq_nonneg _)
  · intro q hq hq' hq'' hfix
    refine hu (y:=(t,q)) ?_ hfix
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, abs_of_pos tpos, abs_of_nonneg hq]
    exact max_lt htR (max_lt (hq'.trans_lt ((lt_div_iff₀ ha0).mp htR')) hq'')

end ICLBorel.Small

namespace ICLBorel
open ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L u : ℝ}

/-- The local crossing of the pair is unique for each sufficiently
small sample ratio. Its remainder has a quadratic bound. -/
theorem local_crossing (hk : 0 < κ) (ha : 2 < α) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hne : x ≠ z) :
    ∃ C R t₀ : ℝ, 0 < C ∧ 0 < R ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < t₀ →
      ∃ ρ s : ℝ, 0 < ρ ∧ |ρ - critical α| < R ∧ 0 < s ∧ δ α ρ < σ μ κ s ∧
        ratio μ κ s (δ α ρ) = τ ∧ K μ κ s (δ α ρ) ρ x = K μ κ s (δ α ρ) ρ z ∧
        |ρ - critical α - τ * ((x+z-2*star μ κ (2/(α-2))) / (1-2/α))| ≤ C * τ^2 ∧
        ∀ r l : ℝ, 0 ≤ r → |r - critical α| < R → 0 < l → δ α r < σ μ κ l →
          ratio μ κ l (δ α r) = τ → K μ κ l (δ α r) r x = K μ κ l (δ α r) r z →
          r = ρ ∧ l = s := by
  obtain ⟨C,R,t₀,hC,hR,ht₀,ht₀',h⟩ := chart μ hk ha x z
  refine ⟨C,R,t₀,hC,hR,ht₀,ht₀',?_⟩
  intro τ hτ hτ'
  obtain ⟨⟨u,ρ⟩,hu,hr,hm,hr',he,hb,huniq⟩ := h τ hτ hτ'
  change 0 < u at hu
  change 0 < ρ at hr
  have hs : 0 < u⁻¹ := by positivity
  have hσ : δ α ρ < σ μ κ u⁻¹ := by
    change 0 < A μ κ u - u * δ α ρ at hm
    rw [σ, ← A_at_inv μ hs, inv_inv, inv_mul_eq_div, lt_div_iff₀ hu, mul_comm]
    exact sub_pos.mp hm
  obtain ⟨ht,heq⟩ := (crossing_fixed_iff μ hk ha hr.le hs hσ hx hz hne (τ:=τ)).mp
    (by simpa only [inv_inv] using he)
  rw [factor_zero μ hk ha] at hb
  refine ⟨ρ,u⁻¹,hr,hr',hs,hσ,ht,heq,hb,?_⟩
  intro r l hr0 hr1 hl hl' ht' he'
  have ha0 : 0 < α := by linarith
  have hd : 0 < δ α r := by unfold δ; positivity
  have htlo := (scale_lower μ hk hd hl hl').1
  rw [ht', δ, div_mul_eq_mul_div, div_le_iff₀ ha0] at htlo
  have hl0 : 0 < l⁻¹ := by positivity
  have hl1 : l⁻¹ ≤ τ * α := by linarith only [htlo,mul_nonneg hr0 hl0.le]
  have hfix := (crossing_fixed_iff μ hk ha hr0 hl hl' hx hz hne).mpr ⟨ht',he'⟩
  have hpair := huniq (l⁻¹,r) hl0.le hl1 hr1 hfix
  have hfst : l⁻¹ = u := congrArg Prod.fst hpair
  exact ⟨congrArg Prod.snd hpair, by rw [← hfst,inv_inv]⟩

end ICLBorel
