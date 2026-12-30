import Alignment.BorelScale
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Regular coordinates at u = 1/s = 0 for the small-sample limit.
The two coefficient functions P and Q multiply the constant and linear
terms in the divided difference of the directional quadratic. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel
namespace Small

variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L : ℝ}

def first (u : ℝ) : ℝ :=
  ∫ x, x / (1 + u * x) ∂μ.dist

def second (u : ℝ) : ℝ :=
  ∫ x, (x / (1 + u * x)) ^ 2 ∂μ.dist

def A (κ u : ℝ) : ℝ := 1 - u * first μ u / κ
def B (κ u : ℝ) : ℝ :=
  (κ - u * first μ u) / (κ - u ^ 2 * second μ u)
def E (κ d u : ℝ) : ℝ := u * d / A μ κ u
def V (κ d u : ℝ) : ℝ := 1 - E μ κ d u
def T (κ d u : ℝ) : ℝ :=
  first μ u + (d / A μ κ u) * (1 - u * first μ u)
def D (κ d u : ℝ) : ℝ :=
  d * (1 - u * first μ u) +
    (A μ κ u - u * d) * B μ κ u * (first μ u - u * second μ u)
def R₀ (κ d ρ u : ℝ) : ℝ :=
  (ρ + d * (2 * (u * first μ u) - 1)) / D μ κ d u
def P (κ d ρ u : ℝ) : ℝ :=
  (R₀ μ κ d ρ u * (V μ κ d u * B μ κ u - E μ κ d u) - 1) /
    (V μ κ d u * T μ κ d u)
def Q (κ d ρ u : ℝ) : ℝ :=
  B μ κ u * R₀ μ κ d ρ u / T μ κ d u
def slope (d ρ : ℝ) : ℝ := (ρ - 1 - 2*d) / (1+d)^2

theorem first_zero : first μ 0 = 1 := by simp [first, μ.mean]
theorem A_zero : A μ κ 0 = 1 := by simp [A]
theorem B_zero (hk : 0 < κ) : B μ κ 0 = 1 := by simp [B, hk.ne']
theorem E_zero : E μ κ d 0 = 0 := by simp [E]
theorem V_zero : V μ κ d 0 = 1 := by simp [V, E_zero]
theorem T_zero : T μ κ d 0 = 1+d := by simp [T, first_zero, A_zero]
theorem D_zero (hk : 0 < κ) : D μ κ d 0 = 1+d := by
  simp [D, A_zero, B_zero μ hk, first_zero, add_comm]
theorem P_zero (hk : 0 < κ) (hd : 0 < d) :
    P μ κ d ρ 0 = slope d ρ := by
  simp only [P, R₀, D_zero μ hk, V_zero, B_zero μ hk, E_zero, T_zero, slope,
    zero_mul, one_mul, mul_one, sub_zero]
  have h1 : (1:ℝ) + d ≠ 0 := by positivity
  field_simp
  ring

/-- On the open half-line u > -1/(2J), every denominator is at
least 1/2, uniformly over x in the support. -/
def frac (u x : ℝ) : ℝ := x / (1 + u*x)

theorem frac_meas (u : ℝ) : Measurable (frac u) :=
  measurable_id'.div (measurable_const.add (measurable_const.mul measurable_id'))

theorem frac_bound {u : ℝ} (hJ : 0 < J) (hu : -(1/(2*J)) < u) (hx : 0 ≤ x) (hx' : x ≤ J) :
    1/2 ≤ 1 + u*x ∧ 0 ≤ frac u x ∧ frac u x ≤ 2*J := by
  have he : 1/(2*J)*J = 1/2 := by field_simp
  have hp : (1:ℝ)/2 ≤ 1 + u*x := by
    linarith only [mul_le_mul_of_nonneg_right hu.le hx,
      mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 1/(2*J)), he]
  have hp' : 0 < 1 + u*x := by linarith only [hp]
  exact ⟨hp, div_nonneg hx hp'.le, (div_le_iff₀ hp').mpr
    (by linarith only [hx', mul_le_mul_of_nonneg_left hp hJ.le])⟩

theorem frac_deriv {u : ℝ} (hp : 1/2 ≤ 1 + u*x) :
    HasDerivAt (fun r => frac r x) (-(frac u x)^2) u := by
  have hp' : 0 < 1 + u*x := by linarith
  have hd := (hasDerivAt_const u x).fun_div (((hasDerivAt_id' u).mul_const x).const_add 1) hp'.ne'
  unfold frac
  convert hd using 1
  field_simp
  ring

theorem first_derivative : HasDerivAt (first μ) (-(second μ 0)) 0 := by
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  have h0 : -(1/(2*J)) < 0 := by exact neg_lt_zero.mpr (by positivity)
  have hi : Integrable (frac 0) μ.dist := by
    rw [show frac 0 = (fun x => x) by funext x; simp [frac]]
    exact int_x μ
  have hb : ∀ᵐ x ∂μ.dist, ∀ u ∈ Ioi (-(1/(2*J))), ‖-(frac u x)^2‖ ≤ (2*J)^2 := by
    filter_upwards [μ.support] with x hx
    intro u hu
    obtain ⟨_, hl, hh⟩ := frac_bound hJ hu hx.1 hx.2
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hl hh 2
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.dist)
    (F := frac) (F' := fun u x => -(frac u x)^2) (bound := fun _ => (2*J)^2)
    (Ioi_mem_nhds h0)
    (Eventually.of_forall fun r => (frac_meas r).aestronglyMeasurable)
    hi (((frac_meas 0).pow_const (2:ℕ)).neg).aestronglyMeasurable
    hb (integrable_const _) (μ.support.mono fun _ hx r hr =>
      frac_deriv (frac_bound hJ hr hx.1 hx.2).1)).2
  rw [integral_neg] at he
  exact he

theorem first_diff : DifferentiableAt ℝ (first μ) 0 :=
  (first_derivative μ).differentiableAt

theorem second_diff : DifferentiableAt ℝ (second μ) 0 := by
  have hJ : 0 < J := by linarith only [limit_ge_one μ]
  have h0 : -(1/(2*J)) < 0 := by exact neg_lt_zero.mpr (by positivity)
  have hi : Integrable (fun x => frac 0 x ^ 2) μ.dist := by
    apply (integrable_const ((2*J)^2)).mono' ((frac_meas 0).pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [μ.support] with x hx
    obtain ⟨_, hl, hh⟩ := frac_bound hJ h0 hx.1 hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hl hh 2
  have hb : ∀ᵐ x ∂μ.dist, ∀ u ∈ Ioi (-(1/(2*J))), ‖-(2*(frac u x)^3)‖ ≤ 2*(2*J)^3 := by
    filter_upwards [μ.support] with x hx
    intro u hu
    obtain ⟨_, hl, hh⟩ := frac_bound hJ hu hx.1 hx.2
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*(frac u x)^3)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hh 3) (by norm_num)
  have he : ∀ᵐ x ∂μ.dist, ∀ u ∈ Ioi (-(1/(2*J))),
      HasDerivAt (fun r => frac r x ^ 2) (-(2*(frac u x)^3)) u := by
    filter_upwards [μ.support] with x hx
    intro u hu
    convert (frac_deriv (frac_bound hJ hu hx.1 hx.2).1).pow 2 using 1
    norm_num
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.dist)
    (F := fun u x => frac u x ^ 2) (F' := fun u x => -(2*(frac u x)^3))
    (bound := fun _ => 2*(2*J)^3) (Ioi_mem_nhds h0)
    (Eventually.of_forall fun r => ((frac_meas r).pow_const (2:ℕ)).aestronglyMeasurable)
    hi ((measurable_const.mul ((frac_meas 0).pow_const (3:ℕ))).neg).aestronglyMeasurable
    hb (integrable_const _) he).2.differentiableAt

theorem coefficients_diff (hk : 0 < κ) (hd : 0 < d) (ρ : ℝ) :
    DifferentiableAt ℝ (P μ κ d ρ) 0 ∧ DifferentiableAt ℝ (Q μ κ d ρ) 0 := by
  have hf := first_diff μ
  have hs := second_diff μ
  have ha : DifferentiableAt ℝ (A μ κ) 0 := by
    unfold A
    fun_prop (disch := exact hk.ne')
  have hb : DifferentiableAt ℝ (B μ κ) 0 := by
    unfold B
    fun_prop (disch := simp [hk.ne'])
  have he : DifferentiableAt ℝ (E μ κ d) 0 := by
    unfold E
    fun_prop (disch := simp [A_zero])
  have hv : DifferentiableAt ℝ (V μ κ d) 0 := by unfold V; fun_prop
  have ht : DifferentiableAt ℝ (T μ κ d) 0 := by
    unfold T
    fun_prop (disch := simp [A_zero])
  have hd' : DifferentiableAt ℝ (D μ κ d) 0 := by unfold D; fun_prop
  have h1 : (1:ℝ) + d ≠ 0 := by positivity
  have hr : DifferentiableAt ℝ (R₀ μ κ d ρ) 0 := by
    unfold R₀
    fun_prop (disch := simp [D_zero μ hk, h1])
  constructor
  · unfold P
    fun_prop (disch := simp [V_zero, T_zero, h1])
  · unfold Q
    fun_prop (disch := simp [T_zero, h1])

/-- The order bounds have no dependence on the two eigenvalues compared. -/
theorem local_bounds (hk : 0 < κ) (hd : 0 < d) (ρ : ℝ) :
    ∃ r C J : ℝ, 0 < r ∧ 0 < C ∧ 0 < J ∧ ∀ u : ℝ, 0 < u → u < r →
      |P μ κ d ρ u - slope d ρ| ≤ C * u ∧ |Q μ κ d ρ u| ≤ J := by
  obtain ⟨hp,hq⟩ := coefficients_diff μ hk hd ρ
  obtain ⟨C,hC⟩ := hp.isBigO_sub.bound
  obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff.mp
    (hC.and (hq.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))))
  refine ⟨r, |C|+1, |Q μ κ d ρ 0|+1, hr, by positivity, by positivity, ?_⟩
  intro u hu hu'
  obtain ⟨hp',hq'⟩ := hg (y := u) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hu])
  constructor
  · simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hu, P_zero μ hk hd] at hp'
    exact hp'.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (by linarith)) hu.le)
  · simpa only [Real.norm_eq_abs] using hq'.le

end Small
end ICLBorel


/-! Exact bridge between normalized coordinates and the original quadratic. -/
namespace ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L : ℝ}

theorem first_at_inv (hs : 0 < s) : s⁻¹ * first μ s⁻¹ = h μ s := by
  unfold first h y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [μ.support] with x hx'
  have hx := hx'.1
  have hp : 0 < 1 + s⁻¹ * x := by positivity
  have hp' : 0 < s + x := by positivity
  field_simp

theorem second_at_inv (hs : 0 < s) : s⁻¹ ^ 2 * second μ s⁻¹ = h₂ μ s := by
  unfold second h₂ y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [μ.support] with x hx'
  have hx := hx'.1
  have hp : 0 < 1 + s⁻¹ * x := by positivity
  have hp' : 0 < s + x := by positivity
  field_simp

theorem A_at_inv (hs : 0 < s) :
    A μ κ s⁻¹ = 1 - h μ s / κ := by rw [A, first_at_inv μ hs]

theorem B_at_inv (hs : 0 < s) :
    B μ κ s⁻¹ = b μ κ s := by
  rw [B, first_at_inv μ hs, second_at_inv μ hs, b]

theorem E_at_inv (hs : 0 < s) :
    E μ κ d s⁻¹ = ε μ κ s d := by
  rw [E, ε, A_at_inv μ hs, σ, div_mul_eq_div_div, div_eq_inv_mul d s]

theorem D_at_inv (hs : 0 < s) :
    D μ κ d s⁻¹ = den μ κ s d := by
  rw [D, den, A_at_inv μ hs, B_at_inv μ hs, σ, θ, first_at_inv μ hs,
    ← second_at_inv μ hs, ← first_at_inv μ hs]
  field_simp

theorem R_at_inv (hs : 0 < s) :
    R₀ μ κ d ρ s⁻¹ = R μ κ s d ρ := by
  rw [R₀, R, first_at_inv μ hs, D_at_inv μ hs]

theorem T_at_inv (hs : 0 < s) :
    T μ κ d s⁻¹ = s * ratio μ κ s d := by
  have hs' : s * h μ s = first μ s⁻¹ := by
    rw [← first_at_inv μ hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hek : s * ε μ κ s d = d / A μ κ s⁻¹ := by
    rw [← E_at_inv μ hs, E, ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [T, first_at_inv μ hs, ← hs', ← hek, ratio]
  ring

theorem y_sub (hs : 0 < s) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    y s x - y s z = (x - z) / s * ((1 - y s x) * (1 - y s z)) := by
  have hp : 0 < s + x := by positivity
  have hp' : 0 < s + z := by positivity
  unfold y
  field_simp
  ring

theorem divided_difference (hs : 0 < s) (hv : 0 < 1 - ε μ κ s d)
    (ht : 0 < ratio μ κ s d) (hx : 0 ≤ x) (hz : 0 ≤ z) (hne : x ≠ z) :
    (K μ κ s d ρ x - K μ κ s d ρ z) / (x-z) =
      ratio μ κ s d * (((1 - y s x) * (1 - y s z)) *
        (P μ κ d ρ s⁻¹ - Q μ κ d ρ s⁻¹ * (y s x + y s z))) := by
  have heq : K μ κ s d ρ x - K μ κ s d ρ z =
      (y s x - y s z) * (R μ κ s d ρ * ((1-ε μ κ s d) * b μ κ s *
        (1 - y s x - y s z) - ε μ κ s d) - 1) / (1-ε μ κ s d) := by
    unfold K
    rw [← sub_div]
    congr 1
    ring
  have hdiff := sub_ne_zero.mpr hne
  rw [heq, y_sub hs hx hz, P, Q, R_at_inv μ hs, V, B_at_inv μ hs, E_at_inv μ hs,
    T_at_inv μ hs]
  field_simp
  ring

end ICLBorel.Small


/-! The uniform small-ratio expansion for bounded spectra. A single bound applies to every distinct
pair of comparison points in [0,L], including arbitrarily close pairs. -/

namespace ICLBorel.Small
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L : ℝ}

theorem scale_lower (hk : 0 < κ) (hd : 0 < d) (hs : 0 < s) (hσ : d < σ μ κ s) :
    d * s⁻¹ ≤ ratio μ κ s d ∧ 0 < 1 - ε μ κ s d := by
  obtain ⟨hl, hm, _, _⟩ := moments μ hs
  have hh := hl.trans hm
  have hσ' : σ μ κ s ≤ s :=
    mul_le_of_le_one_right hs.le (sub_le_self _ (div_nonneg hh hk.le))
  have hv : 0 < 1 - ε μ κ s d := sub_pos.mpr ((div_lt_one (hd.trans hσ)).mpr hσ)
  refine ⟨?_, hv⟩
  have hv' : d / s ≤ ε μ κ s d :=
    div_le_div_of_nonneg_left hd.le (hd.trans hσ) hσ'
  rw [← div_eq_mul_inv, ratio]
  linarith only [hv', mul_nonneg hv.le hh]

theorem normalized_error {a b c y z : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |(1-y)*(1-z) * (a - b * (y+z)) - c| ≤ |a-c| + (|b| + |c|) * (y+z) := by
  let S := (1-y)*(1-z)
  have hlo : 0 ≤ S := mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hz')
  have hhi : S ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hy')
    (sub_le_self _ hz)).trans (sub_le_self _ hy)
  have herr : 1-S ≤ y+z := by dsimp [S]; linarith only [mul_nonneg hy hz]
  calc
    _ = |S * ((a-c) + (-b) * (y+z)) + (1-S) * (-c)| := by
      unfold S
      congr 1
      ring
    _ ≤ |S * ((a-c) + (-b) * (y+z))| + |(1-S) * (-c)| := abs_add_le _ _
    _ ≤ |a-c| + |b| * (y+z) + (y+z) * |c| := by
      rw [abs_mul, abs_mul (1-S), abs_of_nonneg hlo,
        abs_of_nonneg (sub_nonneg.mpr hhi), abs_neg c]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right herr (abs_nonneg _))
      calc
        _ ≤ |(a-c) + (-b) * (y+z)| := mul_le_of_le_one_left (abs_nonneg _) hhi
        _ ≤ |a-c| + |(-b) * (y+z)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_neg, abs_of_nonneg (add_nonneg hy hz)]
    _ = _ := by ring

theorem y_upper (hs : 0 < s) (hx : x ∈ Set.Icc (0:ℝ) L) : y s x ≤ L * s⁻¹ := by
  unfold y
  rw [← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left hx.1 hs (le_add_of_nonneg_right hx.1)).trans
    (div_le_div_of_nonneg_right hx.2 hs.le)

theorem slope_bound (hk : 0 < κ) (hd : 0 < d) (ρ : ℝ) (hL : 0 ≤ L) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∀ s : ℝ, 0 < s → d < σ μ κ s → ratio μ κ s d = τ →
        ∀ x ∈ Set.Icc (0:ℝ) L, ∀ z ∈ Set.Icc (0:ℝ) L, x ≠ z →
          |(K μ κ s d ρ x - K μ κ s d ρ z)/(x-z) - slope d ρ * τ| ≤ C * τ^2 := by
  obtain ⟨r,C,J,hr,hC,hJ,hbound⟩ := local_bounds μ hk hd ρ
  let N := C + (J + |slope d ρ|) * (2 * L)
  have hN : 0 < N := by unfold N; positivity
  refine ⟨N / d, min 1 (d*r), by positivity, by positivity, min_le_left _ _, ?_⟩
  intro τ hτ hτ' s hs hσ ht x hx z hz hne
  obtain ⟨hlo,hv⟩ := scale_lower μ hk hd hs hσ
  rw [ht] at hlo
  have hu : 0 < s⁻¹ := by positivity
  have hu' : s⁻¹ < r :=
    lt_of_mul_lt_mul_left (hlo.trans_lt (lt_min_iff.mp hτ').2) hd.le
  obtain ⟨hp,hq⟩ := hbound _ hu hu'
  obtain ⟨hy, hy'⟩ := y_bounds hs hx.1
  obtain ⟨hz0,hz1⟩ := y_bounds hs hz.1
  have hs' := y_upper hs hx
  have hs'' := y_upper hs hz
  have hmain := normalized_error (a:=P μ κ d ρ s⁻¹) (b:=Q μ κ d ρ s⁻¹)
    (c:=slope d ρ) hy hy'.le hz0 hz1.le
  have hn := add_le_add hp (mul_le_mul (add_le_add_left hq |slope d ρ|)
    (add_le_add hs' hs'') (add_nonneg hy hz0) (by positivity))
  rw [divided_difference μ hs hv (by rwa [ht]) hx.1 hz.1 hne, ht, mul_comm (slope d ρ) τ,
    ← mul_sub, abs_mul, abs_of_pos hτ]
  apply le_trans (mul_le_mul_of_nonneg_left (hmain.trans hn) hτ.le)
  calc
    _ = τ * (N * s⁻¹) := by unfold N; ring
    _ ≤ τ * (N * (τ / d)) := by
      apply mul_le_mul_of_nonneg_left _ hτ.le
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr (by rwa [mul_comm])) hN.le
    _ = _ := by ring

end ICLBorel.Small


/-! The sign and the sharp threshold in the context ratio. -/
namespace ICLBorel
variable {J : ℝ} (μ : Law J) {κ s d ρ α τ x z L : ℝ}

/-- The small-ratio expansion for every bounded spectral law. The constants
do not depend on either test point or their spacing. -/
theorem small_ratio_expansion (hk : 0 < κ) (ha : 0 < α) (hr : 0 ≤ ρ) (hL : 0 ≤ L) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
        ∀ x ∈ Set.Icc (0:ℝ) L, ∀ z ∈ Set.Icc (0:ℝ) L, x ≠ z →
          |(K μ κ s (δ α ρ) ρ x - K μ κ s (δ α ρ) ρ z)/(x-z)
              - (ρ - 1 - 2*δ α ρ)/(1+δ α ρ)^2 * τ| ≤ C * τ^2 := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  obtain ⟨C,t,hC,ht,ht',h⟩ := Small.slope_bound μ hk hd ρ hL
  refine ⟨C,t,hC,ht,ht', ?_⟩
  intro τ hτ hτ'
  obtain ⟨s,⟨hs,hσ,he⟩,hu⟩ := unique_scale μ hk hd hτ (hτ'.trans_le ht')
  exact ⟨s, ⟨hs,hσ,he,h τ hτ hτ' s hs hσ he⟩, fun _ h => hu _ ⟨h.1,h.2.1,h.2.2.1⟩⟩

/-- Uniform limit of the directional slope divided by the sample ratio.
The scale s is the unique positive admissible solution of the scalar equation. -/
theorem small_ratio_limit (hk : 0 < κ) (ha : 0 < α) (hr : 0 ≤ ρ) (hL : 0 ≤ L)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
        ∀ x ∈ Set.Icc (0:ℝ) L, ∀ z ∈ Set.Icc (0:ℝ) L, x ≠ z →
          |(K μ κ s (δ α ρ) ρ x - K μ κ s (δ α ρ) ρ z)/(x-z)/τ
              - (ρ - 1 - 2*δ α ρ)/(1+δ α ρ)^2| < η := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  obtain ⟨C,t,hC,ht,ht',h⟩ := Small.slope_bound μ hk hd ρ hL
  refine ⟨min t (η/C), by positivity, (min_le_left _ _).trans ht', ?_⟩
  intro τ hτ hτ'
  obtain ⟨lt,lt'⟩ := lt_min_iff.mp hτ'
  obtain ⟨s,⟨hs,hσ,he⟩,hu⟩ := unique_scale μ hk hd hτ (lt.trans_le ht')
  refine ⟨s, ⟨hs,hσ,he,?_⟩, fun _ h => hu _ ⟨h.1,h.2.1,h.2.2.1⟩⟩
  intro x hx z hz hne
  rw [div_sub' hτ.ne', mul_comm τ ((ρ - 1 - 2*δ α ρ)/(1+δ α ρ)^2), abs_div, abs_of_pos hτ, div_lt_iff₀ hτ]
  have hb := h τ hτ lt s hs hσ he x hx z hz hne
  unfold Small.slope at hb
  have hsmall := (lt_div_iff₀ hC).mp lt'
  exact hb.trans_lt (by linarith only [mul_lt_mul_of_pos_right hsmall hτ])

theorem positive_slope (ha : 2 < α) (hr : (α+2)/(α-2) < ρ) :
    0 < (ρ - 1 - 2*δ α ρ)/(1+δ α ρ)^2 := by
  have ha0 : 0 < α := by linarith
  have hn := (div_lt_iff₀ (sub_pos.mpr ha)).mp hr
  have hr0 : 0 < ρ := lt_trans (div_pos (by linarith) (sub_pos.mpr ha)) hr
  have hp : 0 < ρ - 1 - 2*δ α ρ := by
    unfold δ
    rw [← mul_div_assoc, sub_pos, div_lt_iff₀ ha0]
    linarith only [hn]
  exact div_pos hp (by unfold δ; positivity)

theorem negative_slope (ha : 2 < α) (hr : 0 ≤ ρ) (hl : ρ < (α+2)/(α-2)) :
    (ρ - 1 - 2*δ α ρ)/(1+δ α ρ)^2 < 0 := by
  have ha0 : 0 < α := by linarith
  have hn := (lt_div_iff₀ (sub_pos.mpr ha)).mp hl
  have hp : ρ - 1 - 2*δ α ρ < 0 := by
    unfold δ
    rw [← mul_div_assoc, sub_neg, lt_div_iff₀ ha0]
    linarith only [hn]
  exact div_neg_of_neg_of_pos hp (by unfold δ; positivity)



/-- For every supercritical noise level, the direction costs are strictly
increasing throughout the comparison interval once the sample ratio is small. -/
theorem eventually_increasing (hk : 0 < κ) (ha : 2 < α)
    (hr : (α+2)/(α-2) < ρ) (hL : 0 ≤ L) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃ s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
        StrictMonoOn (K μ κ s (δ α ρ) ρ) (Set.Icc (0:ℝ) L) := by
  have ha0 : 0 < α := by linarith
  have hr0 := lt_trans (div_pos (by linarith : 0 < α+2) (sub_pos.mpr ha)) hr
  obtain ⟨t,ht,ht',h⟩ := small_ratio_limit μ hk ha0 hr0.le hL
    (positive_slope ha hr)
  refine ⟨t,ht,ht',?_⟩
  intro τ hτ hτ'
  obtain ⟨s,⟨hs,hσ,he,hb⟩,_⟩ := h τ hτ hτ'
  refine ⟨s,hs,hσ,he,?_⟩
  intro z hz x hx hzx
  have hp := (abs_lt.mp (hb x hx z hz hzx.ne')).1
  have hfrac : 0 < (K μ κ s (δ α ρ) ρ x - K μ κ s (δ α ρ) ρ z)/(x-z)/τ := by
    linarith only [hp]
  rw [lt_div_iff₀ hτ, zero_mul, lt_div_iff₀ (sub_pos.mpr hzx), zero_mul] at hfrac
  exact sub_pos.mp hfrac

/-- For every subcritical noise level, the direction costs are strictly
decreasing throughout the comparison interval once the sample ratio is small. -/
theorem eventually_decreasing (hk : 0 < κ) (ha : 2 < α)
    (hr : 0 ≤ ρ) (hl : ρ < (α+2)/(α-2)) (hL : 0 ≤ L) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃ s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
        StrictAntiOn (K μ κ s (δ α ρ) ρ) (Set.Icc (0:ℝ) L) := by
  have ha0 : 0 < α := by linarith
  obtain ⟨t,ht,ht',h⟩ := small_ratio_limit μ hk ha0 hr hL
    (neg_pos.mpr (negative_slope ha hr hl))
  refine ⟨t,ht,ht',?_⟩
  intro τ hτ hτ'
  obtain ⟨s,⟨hs,hσ,he,hb⟩,_⟩ := h τ hτ hτ'
  refine ⟨s,hs,hσ,he,?_⟩
  intro z hz x hx hzx
  have hp := (abs_lt.mp (hb x hx z hz hzx.ne')).2
  have hfrac : (K μ κ s (δ α ρ) ρ x - K μ κ s (δ α ρ) ρ z)/(x-z)/τ < 0 := by
    linarith only [hp]
  rw [div_lt_iff₀ hτ, zero_mul, div_lt_iff₀ (sub_pos.mpr hzx), zero_mul] at hfrac
  exact sub_neg.mp hfrac

end ICLBorel
