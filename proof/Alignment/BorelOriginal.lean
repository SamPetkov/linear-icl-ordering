import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Alignment.BorelScale
import Mathlib.Algebra.BigOperators.Field

/-! The deterministic resolvent for arbitrary positive task and context ratios.
The auxiliary parameter d denotes the context noise δ. The physical noise
variance is ρ. All spectral averages are with respect to the same Borel probability law. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel

variable {L : ℝ} (μ : Law L) {κ α ρ d s x z τ : ℝ}

def v (κ s d : ℝ) : ℝ := 1 - ε μ κ s d
def tEff (κ s d : ℝ) : ℝ := σ μ κ s - d
def M (κ s : ℝ) : ℝ := (1 - h μ s) / σ μ κ s
def M' (κ s : ℝ) : ℝ := (b μ κ s * θ μ s - (1 - h μ s)) / σ μ κ s ^ 2
def F (κ s x : ℝ) : ℝ := 1 / ((1 - h μ s / κ) * x + σ μ κ s)
def F' (κ s x : ℝ) : ℝ := (1 - y s x) * (b μ κ s * y s x - 1) / σ μ κ s ^ 2

def qnum (κ s d ρ : ℝ) : ℝ :=
  ρ + σ μ κ s - σ μ κ s ^ 2 * M μ κ s -
    tEff μ κ s d * (1 - 2 * σ μ κ s * M μ κ s - σ μ κ s ^ 2 * M' μ κ s)
def qden (κ s d τ : ℝ) : ℝ :=
  τ - (1 - 2 * tEff μ κ s d * M μ κ s - tEff μ κ s d ^ 2 * M' μ κ s)
def q (κ s d ρ τ : ℝ) : ℝ := qnum μ κ s d ρ / qden μ κ s d τ
def cost (κ s d ρ τ x : ℝ) : ℝ :=
  q μ κ s d ρ τ * F μ κ s x +
    (q μ κ s d ρ τ * tEff μ κ s d - σ μ κ s ^ 2) * F' μ κ s x

theorem F_eq (hs : 0 < s) (hx : 0 ≤ x) :
    F μ κ s x = (1 - y s x) / σ μ κ s := by
  have hxp := add_pos_of_pos_of_nonneg hs hx
  have hy : 1 - y s x = s / (s + x) := by
    unfold y
    field_simp
    ring
  unfold F σ
  by_cases ha : 1 - h μ s / κ = 0
  · rw [ha, zero_mul, mul_zero, add_zero, div_zero, div_zero]
  have hm : (1 - h μ s / κ) * x + s * (1 - h μ s / κ) ≠ 0 := by
    rw [mul_comm _ x, ← add_mul, add_comm x s]
    exact mul_ne_zero hxp.ne' ha
  rw [hy, div_eq_div_iff hm (mul_ne_zero hs.ne' ha), div_mul_eq_mul_div, eq_div_iff hxp.ne']
  ring

theorem M_eq (hs : 0 < s) : M μ κ s = ∫ x, F μ κ s x ∂μ.dist := by
  calc
    _ = ∫ x, (1 - y s x) / σ μ κ s ∂μ.dist := by
      rw [integral_div, integral_sub (integrable_const _) (int_y μ hs)]
      simp [M, h]
    _ = _ := integral_congr_ae (μ.support.mono fun _ hx => (F_eq μ hs hx.1).symm)

theorem M'_eq (hs : 0 < s) : M' μ κ s = ∫ x, F' μ κ s x ∂μ.dist := by
  have iy := int_y μ hs
  have iz := int_y₂ μ hs
  calc
    _ = ∫ x, (b μ κ s * (y s x - y s x ^ 2) - (1 - y s x)) / σ μ κ s ^ 2 ∂μ.dist := by
      have hi : Integrable (fun x => y s x - y s x ^ 2) μ.dist := iy.sub iz
      have hj : Integrable (fun x => 1 - y s x) μ.dist := (integrable_const _).sub iy
      rw [integral_div, integral_sub (hi.const_mul _) hj,
        integral_const_mul, integral_sub iy iz, integral_sub (integrable_const _) iy]
      simp [M', θ, h, h₂]
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by unfold F'; ring)

theorem v_pos (hd : 0 < d) (hp : d < σ μ κ s) : 0 < v μ κ s d :=
  sub_pos.mpr ((div_lt_one (hd.trans hp)).mpr hp)

theorem den_pos (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s) :
    0 < den μ κ s d := by
  obtain ⟨_, hh, h1, _⟩ := moments μ hs
  obtain ⟨ha, hb, _⟩ := b_bounds μ hκ hs (below_kappa μ hκ hs (hd.trans hp))
  exact add_pos_of_pos_of_nonneg (mul_pos hd (sub_pos.mpr h1))
    (mul_nonneg (mul_pos (sub_pos.mpr hp) (ha.trans_le hb)).le (sub_nonneg.mpr hh))

theorem qnum_eq (hp : 0 < σ μ κ s) :
    qnum μ κ s d ρ = ρ + d * h μ s + tEff μ κ s d * b μ κ s * θ μ s := by
  unfold qnum tEff M M'
  field_simp
  ring

theorem qden_eq (hp : 0 < σ μ κ s) (he : ratio μ κ s d = τ) :
    qden μ κ s d τ = v μ κ s d * den μ κ s d / σ μ κ s := by
  rw [← he]
  unfold qden ratio tEff v ε den M M'
  field_simp
  ring

theorem qden_pos (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) : 0 < qden μ κ s d τ := by
  rw [qden_eq μ (hd.trans hp) he]
  exact div_pos (mul_pos (v_pos μ hd hp) (den_pos μ hκ hs hd hp)) (hd.trans hp)

theorem R_eq (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) :
    R μ κ s d ρ = v μ κ s d * q μ κ s d ρ τ / σ μ κ s - 1 := by
  have hp' := hd.trans hp
  have hv := v_pos μ hd hp
  have hD := den_pos μ hκ hs hd hp
  unfold R q
  rw [qnum_eq μ hp', qden_eq μ hp' he]
  field_simp
  unfold den tEff
  ring

theorem cost_eq (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) (hx : 0 ≤ x) :
    cost μ κ s d ρ τ x = K μ κ s d ρ x := by
  have hp' := hd.trans hp
  have hv : 0 < 1 - ε μ κ s d := v_pos μ hd hp
  unfold cost K F'
  rw [R_eq μ hκ hs hd hp he, F_eq μ hs hx]
  unfold v
  field_simp
  unfold ε tEff
  field_simp
  ring

theorem pair_difference (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    v μ κ s d * (cost μ κ s d ρ τ x - cost μ κ s d ρ τ z) =
      (y s x - y s z) * (R μ κ s d ρ *
        (v μ κ s d * b μ κ s * (1 - y s x - y s z) - ε μ κ s d) - 1) := by
  have hv : 0 < 1 - ε μ κ s d := v_pos μ hd hp
  rw [cost_eq μ hκ hs hd hp he hx, cost_eq μ hκ hs hd hp he hz]
  unfold K v
  rw [mul_sub, mul_div_cancel₀ _ hv.ne', mul_div_cancel₀ _ hv.ne']
  ring

end ICLBorel

end

/-! Equivalence with the original implicit equations, including uniqueness
of the positive pair (A,t). The quantifiers here are over original solutions,
so there is no assumption that a given solution has a normalized representation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel

variable {L : ℝ} (μ : Law L) {κ s d τ a t : ℝ}

def directM (a u : ℝ) : ℝ := ∫ x, 1 / (a * x + u) ∂μ.dist

def solves (κ d τ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧
  p.1 = 1 - (1 - (p.2+d) * directM μ p.1 (p.2+d)) / κ ∧
  p.2 * directM μ p.1 (p.2+d) = 1 - τ

def original (κ s d : ℝ) : ℝ × ℝ := (1 - h μ s / κ, tEff μ κ s d)

theorem direct_avg (ha : 0 < a) (hu : 0 < t) :
    t * directM μ a t = 1 - h μ (t/a) := by
  unfold directM h
  have he : 1 - (∫ x, y (t/a) x ∂μ.dist) = ∫ x, 1 - y (t/a) x ∂μ.dist := by
    rw [integral_sub (integrable_const _) (int_y μ (div_pos hu ha))]
    simp
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [μ.support] with x hx
  have hi := hx.1
  have ht := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hi) hu
  have ht' := add_pos_of_pos_of_nonneg (div_pos hu ha) hi
  unfold y
  field_simp
  ring

theorem as_original (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) : solves μ κ d τ (original μ κ s d) := by
  have hp' := hd.trans hp
  have ha := pos_of_mul_pos_right hp' hs.le
  have ht := sub_pos.mpr hp
  have hm : directM μ (1 - h μ s / κ) (σ μ κ s) = M μ κ s :=
    (M_eq μ hs).symm
  unfold solves original
  dsimp only [tEff]
  rw [sub_add_cancel, hm]
  refine ⟨ha, ht, ?_, ?_⟩
  · unfold M
    rw [mul_div_cancel₀ _ hp'.ne', sub_sub_cancel]
  · rw [← he]
    unfold M ratio ε
    field_simp
    ring

theorem from_original (hd : 0 < d) {p : ℝ × ℝ} (hsol : solves μ κ d τ p) :
    ∃ s : ℝ, 0 < s ∧ d < σ μ κ s ∧ ratio μ κ s d = τ ∧ original μ κ s d = p := by
  rcases p with ⟨a,t⟩
  change 0 < a ∧ 0 < t ∧ a = 1 - (1 - (t+d) * directM μ a (t+d)) / κ ∧
    t * directM μ a (t+d) = 1 - τ at hsol
  obtain ⟨ha, ht, ha', ht'⟩ := hsol
  have hp := add_pos ht hd
  have hm := direct_avg μ ha hp
  rw [hm, sub_sub_cancel] at ha'
  have hσ : σ μ κ ((t+d)/a) = t+d := by
    unfold σ
    rw [← ha', div_mul_cancel₀ _ ha.ne']
  refine ⟨(t+d)/a, div_pos hp ha, by rw [hσ]; linarith, ?_, ?_⟩
  · unfold ratio ε
    rw [hσ, ← hm]
    have hmain : (1 - d/(t+d)) * ((t+d) * directM μ a (t+d)) = t * directM μ a (t+d) := by
      field_simp
      ring
    rw [hmain, ht', sub_sub_cancel]
  · unfold original tEff
    rw [hσ, ← ha', add_sub_cancel_right]

theorem unique_original (hκ : 0 < κ) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃! p : ℝ × ℝ, solves μ κ d τ p := by
  obtain ⟨s, ⟨hs, hp, he⟩, hu⟩ := unique_scale μ hκ hd hτ hτ'
  refine ⟨original μ κ s d, as_original μ hs hd hp he, ?_⟩
  intro p hsol
  obtain ⟨r, hr, hp', he', hr'⟩ := from_original μ hd hsol
  rw [← hr', hu r ⟨hr, hp', he'⟩]

theorem ratio_open (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s) :
    0 < ratio μ κ s d ∧ ratio μ κ s d < 1 := by
  obtain ⟨h0, hh, h1, _⟩ := moments μ hs
  have he : 0 < ε μ κ s d := div_pos hd (hd.trans hp)
  have he' : 0 < 1 - ε μ κ s d := v_pos μ hd hp
  have hlt := mul_pos he (sub_pos.mpr h1)
  have hlt' := mul_pos he' (sub_pos.mpr h1)
  unfold ratio
  constructor <;> linarith only [h0, hh, hlt, hlt']

end ICLBorel

end

/-! Derivatives at fixed spectrum and κ. We first differentiate in s, then
invert σ(s) locally and differentiate M and F in the original variable σ. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel

variable {L : ℝ} (μ : Law L) {κ s x : ℝ}

def speed (κ s : ℝ) : ℝ := 1 - h₂ μ s / κ

theorem speed_pos (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) : 0 < speed μ κ s := by
  obtain ⟨_, hh, _, _⟩ := moments μ hs
  exact sub_pos.mpr ((div_lt_one hκ).mpr (hh.trans_lt (below_kappa μ hκ hs hp)))

theorem speed_id (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    b μ κ s * speed μ κ s * s = σ μ κ s := by
  obtain ⟨_, hh, _, _⟩ := moments μ hs
  have hn := sub_pos.mpr (hh.trans_lt (below_kappa μ hκ hs hp))
  unfold b speed σ
  field_simp

theorem sigma_deriv (hκ : 0 < κ) (hs : 0 < s) :
    HasStrictDerivAt (σ μ κ) (speed μ κ s) s := by
  have hd := (hasStrictDerivAt_id s).mul (((h_deriv μ hs).div_const κ).const_sub 1)
  convert hd using 1
  · rfl
  unfold speed
  simp only [id_eq]
  field_simp
  ring

theorem F_deriv (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) (hx : 0 ≤ x) :
    HasDerivAt (fun r => F μ κ r x) (F' μ κ s x * speed μ κ s) s := by
  have hd := ((y_deriv hs hx).hasDerivAt.const_sub 1).fun_div (sigma_deriv μ hκ hs).hasDerivAt hp.ne'
  have he : (fun r => F μ κ r x) =ᶠ[nhds s] (fun r => (1 - y r x) / σ μ κ r) :=
    Filter.eventually_of_mem (lt_mem_nhds hs) fun r hr => F_eq μ hr hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  unfold F'
  field_simp
  rw [← speed_id μ hκ hs hp]
  ring

theorem M_deriv (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    HasDerivAt (M μ κ) (M' μ κ s * speed μ κ s) s := by
  have hd := ((h_deriv μ hs).hasDerivAt.const_sub 1).fun_div
    (sigma_deriv μ hκ hs).hasDerivAt hp.ne'
  unfold M
  convert hd using 1
  unfold M' θ
  field_simp
  rw [← speed_id μ hκ hs hp]
  ring

/-- A common local inverse for every direction, with both derivative identities
in the original effective-noise coordinate. -/
theorem noise_derivatives (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    ∃ g : ℝ → ℝ, g (σ μ κ s) = s ∧
      (∀ᶠ u in nhds (σ μ κ s), 0 < g u ∧ σ μ κ (g u) = u) ∧
      HasDerivAt g (speed μ κ s)⁻¹ (σ μ κ s) ∧
      HasDerivAt (fun u => M μ κ (g u)) (M' μ κ s) (σ μ κ s) ∧
      ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun u => F μ κ (g u) x) (F' μ κ s x) (σ μ κ s) := by
  have hd := sigma_deriv μ hκ hs
  have hn := (speed_pos μ hκ hs hp).ne'
  let g := hd.localInverse (σ μ κ) (speed μ κ s) s hn
  have hgs : g (σ μ κ s) = s := (hd.eventually_left_inverse hn).self_of_nhds
  have hg : HasDerivAt g (speed μ κ s)⁻¹ (σ μ κ s) := (hd.to_localInverse hn).hasDerivAt
  have hp' : ∀ᶠ u in nhds (σ μ κ s), 0 < g u :=
    hg.continuousAt.eventually (lt_mem_nhds (hgs.symm ▸ hs : 0 < g (σ μ κ s)))
  refine ⟨g, hgs, hp'.and (hd.eventually_right_inverse hn), hg, ?_, ?_⟩
  · have hm : HasDerivAt (M μ κ) (M' μ κ s * speed μ κ s) (g (σ μ κ s)) := by
      rw [hgs]
      exact M_deriv μ hκ hs hp
    simpa only [Function.comp_def, mul_assoc, mul_inv_cancel₀ hn, mul_one] using hm.comp _ hg
  · intro x hx
    have hf : HasDerivAt (fun r => F μ κ r x) (F' μ κ s x * speed μ κ s) (g (σ μ κ s)) := by
      rw [hgs]
      exact F_deriv μ hκ hs hp hx
    simpa only [Function.comp_def, mul_assoc, mul_inv_cancel₀ hn, mul_one] using hf.comp _ hg

end ICLBorel

end

/-! A constructive long-context regime. This is a finite-s bound, uniform
over all directions in [0,L]. It avoids an appeal to the small-τ expansion. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel

variable {B : ℝ} (μ : Law B) {κ α d ρ s x z L τ : ℝ}

def loss (κ d L : ℝ) : ℝ := 4*d + 1/κ + 2*L

/-- Controlling the cost of each correction to the leading sign. -/
theorem bracket_bound (hκ : 0 < κ) (hs : 0 < s) (hlarge : 2/κ ≤ s)
    (hd : 0 < d) (hp : d < σ μ κ s) (hx : 0 ≤ x) (hx' : x ≤ L) (hz : 0 ≤ z)
    (hz' : z ≤ L) :
    1 - loss κ d L/s ≤ v μ κ s d * b μ κ s * (1 - y s x - y s z) - ε μ κ s d := by
  obtain ⟨h0, hh, _, h1⟩ := moments μ hs
  obtain ⟨ha, hb, hb'⟩ := b_bounds μ hκ hs (below_kappa μ hκ hs (hd.trans hp))
  have hσ : s/2 ≤ σ μ κ s := by
    have hu := div_le_div_of_nonneg_right h1 hκ.le
    rw [mul_div_assoc] at hu
    unfold σ
    have hhalf : 1/κ ≤ s/2 := by
      apply (div_le_iff₀ hκ).mpr
      linarith only [(div_le_iff₀ hκ).mp hlarge]
    rw [mul_sub, mul_one]
    exact le_sub_comm.mp (by rw [show s-s/2 = s/2 by ring]; exact hu.trans hhalf)
  have he : ε μ κ s d * s ≤ 2*d := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ (hd.trans hp)]
    linarith only [mul_le_mul_of_nonneg_left hσ hd.le]
  have hbs : (1 - b μ κ s) * s ≤ 1/κ := by
    have hu := div_le_div_of_nonneg_right h1 hκ.le
    rw [mul_div_assoc] at hu
    linarith only [hu, mul_le_mul_of_nonneg_left hb hs.le]
  have hys (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ L) : y s r * s ≤ L := by
    apply le_trans _ hr'
    unfold y
    rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_pos_of_nonneg hs hr)]
    nlinarith only [sq_nonneg r]
  have hysx := hys x hx hx'
  have hysz := hys z hz hz'
  have he0 : 0 ≤ ε μ κ s d := (div_pos hd (hd.trans hp)).le
  have hbv : v μ κ s d * b μ κ s ≤ 1 :=
    (mul_le_of_le_one_left (ha.trans_le hb).le (show v μ κ s d ≤ 1 from sub_le_self _ he0)).trans hb'
  have hdrop := mul_le_of_le_one_left (add_nonneg (y_bounds hs hx).1 (y_bounds hs hz).1) hbv
  have hB : 1 - (2*ε μ κ s d + (1-b μ κ s) + y s x + y s z) ≤
      v μ κ s d * b μ κ s * (1 - y s x - y s z) - ε μ κ s d := by
    unfold v at *
    linarith only [hdrop, mul_nonneg he0 (sub_nonneg.mpr hb')]
  refine le_trans (sub_le_sub_left ?_ 1) hB
  apply (le_div_iff₀ hs).mpr
  unfold loss
  linarith only [he, hbs, hysx, hysz]

theorem den_upper (hκ : 0 < κ) (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s) :
    den μ κ s d ≤ d + 1 := by
  obtain ⟨h0, hh, _, h1⟩ := moments μ hs
  obtain ⟨ha, hb, hb'⟩ := b_bounds μ hκ hs (below_kappa μ hκ hs (hd.trans hp))
  have hσ : σ μ κ s ≤ s :=
    mul_le_of_le_one_right hs.le (sub_le_self _ (div_nonneg (h0.trans hh) hκ.le))
  have ht := sub_pos.mpr hp
  have hu : (σ μ κ s - d) * b μ κ s ≤ s :=
    (mul_le_of_le_one_right ht.le hb').trans ((sub_le_self _ hd.le).trans hσ)
  unfold den
  exact add_le_add (mul_le_of_le_one_right hd.le (sub_le_self _ (h0.trans hh)))
    ((mul_le_mul hu (show θ μ s ≤ h μ s by unfold θ; linarith)
      (sub_nonneg.mpr hh) hs.le).trans h1)

theorem large_s_reversal (hκ : 0 < κ) (hs : 0 < s) (hlarge : 2/κ ≤ s)
    (hd : 0 < d) (hp : d < σ μ κ s) (hr : 1+2*d < ρ)
    (hmargin : loss κ d L * (ρ-d) < s * (ρ-1-2*d))
    (he : ratio μ κ s d = τ) : StrictMonoOn (cost μ κ s d ρ τ) (Set.Icc (0:ℝ) L) := by
  intro z hz x hx hzx
  have hB := bracket_bound μ hκ hs hlarge hd hp hx.1 hx.2 hz.1 hz.2
  have ht : d + 1 < (1 - loss κ d L / s) * (ρ-d) := by
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    rw [mul_comm s _] at hmargin
    linarith only [(div_lt_iff₀ hs).mpr hmargin]
  have hbp : 0 < 1 - loss κ d L/s :=
    pos_of_mul_pos_left (lt_trans (by linarith : 0 < d+1) ht) (by linarith)
  obtain ⟨h0, hh, _, _⟩ := moments μ hs
  have hN : ρ - d ≤ ρ + d * (2 * h μ s - 1) := by
    linarith only [mul_nonneg hd.le (h0.trans hh)]
  have heq := pair_difference μ (ρ := ρ) hκ hs hd hp he hx.1 hz.1
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (v_pos μ hd hp).le
  rw [heq]
  refine mul_pos (sub_pos.mpr (y_lt hs hz.1 hzx)) (sub_pos.mpr ?_)
  unfold R
  rw [div_mul_eq_mul_div, lt_div_iff₀ (den_pos μ hκ hs hd hp), one_mul, mul_comm]
  exact ((den_upper μ hκ hs hd hp).trans_lt ht).trans_le
    (mul_le_mul hB hN (by linarith) (hbp.trans_le hB).le)

/-- Explicit cutoff for τ, depending only on the parameters and L. -/
def cutoff (κ d ρ L : ℝ) : ℝ :=
  d / (d + 2/κ + loss κ d L * (ρ-d) / (ρ-1-2*d))

theorem cutoff_open (hκ : 0 < κ) (hd : 0 < d) (hr : 1+2*d < ρ) (hL : 0 ≤ L) :
    0 < cutoff κ d ρ L ∧ cutoff κ d ρ L < 1 := by
  have hm : 0 < ρ-1-2*d := by linarith
  have hp : 0 < ρ-d := by linarith
  have hu : 0 < loss κ d L := by unfold loss; positivity
  have ha := div_pos (mul_pos hu hp) hm
  have hb : 0 < 2/κ := by positivity
  unfold cutoff
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem small_ratio_reversal (hκ : 0 < κ) (hd : 0 < d) (hr : 1+2*d < ρ) (hL : 0 ≤ L)
    (hτ : 0 < τ) (hτ' : τ ≤ cutoff κ d ρ L) :
    ∃! s : ℝ, 0 < s ∧ d < σ μ κ s ∧ ratio μ κ s d = τ ∧
      StrictMonoOn (cost μ κ s d ρ τ) (Set.Icc (0:ℝ) L) := by
  obtain ⟨s, ⟨hs, hp, he⟩, hu⟩ := unique_scale μ hκ hd hτ
    (hτ'.trans_lt (cutoff_open hκ hd hr hL).2)
  obtain ⟨h0, hh, _, _⟩ := moments μ hs
  have hσ : σ μ κ s ≤ s :=
    mul_le_of_le_one_right hs.le (sub_le_self _ (div_nonneg (h0.trans hh) hκ.le))
  have he' : d/s ≤ τ := by
    refine le_trans (div_le_div_of_nonneg_left hd.le (hd.trans hp) hσ) ?_
    have hv : 0 < 1 - d / σ μ κ s := v_pos μ hd hp
    rw [← he]
    unfold ratio ε
    linarith only [mul_nonneg hv.le (h0.trans hh)]
  have hm : 0 < ρ-1-2*d := by linarith
  have hδ : 0 < ρ-d := by linarith
  have hl : 0 < loss κ d L := by unfold loss; positivity
  have ht := div_pos (mul_pos hl hδ) hm
  have hk : 0 < 2/κ := by positivity
  have hs' : d + 2/κ + loss κ d L * (ρ-d) / (ρ-1-2*d) ≤ s := by
    by_contra hn
    have hbad := lt_of_not_ge hn
    exact (div_lt_div_of_pos_left hd hs hbad).not_ge (he'.trans hτ')
  have hlarge : 2/κ ≤ s := by linarith only [hs', ht, hd]
  have hmargin : loss κ d L * (ρ-d) < s * (ρ-1-2*d) :=
    (div_lt_iff₀ hm).mp (by linarith only [hs', hd, hk])
  exact ⟨s, ⟨hs, hp, he, large_s_reversal μ hκ hs hlarge hd hp hr hmargin he⟩,
    fun _ h => hu _ ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- Long contexts yield a concrete interval of uniform reversal. -/
theorem long_context (hκ : 0 < κ) (hα : 2 < α) (hL : 0 ≤ L) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < cutoff κ (δ α ρ) ρ L ∧ cutoff κ (δ α ρ) ρ L < 1 ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ cutoff κ (δ α ρ) ρ L →
        ∃! s : ℝ, 0 < s ∧ δ α ρ < σ μ κ s ∧ ratio μ κ s (δ α ρ) = τ ∧
          StrictMonoOn (cost μ κ s (δ α ρ) ρ τ) (Set.Icc (0:ℝ) L) := by
  have ha : 0 < α := by linarith
  have ha' : 0 < α-2 := by linarith
  let r := (α+2)/(α-2) + 1
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < δ α r := by unfold δ; positivity
  have hsign : 1 + 2 * δ α r < r := by
    have hm : α+2 < r * (α-2) := by
      exact (div_lt_iff₀ ha').mp (by unfold r; linarith)
    unfold δ
    apply lt_of_mul_lt_mul_right _ ha.le
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ ha.ne']
    linarith only [hm]
  obtain ⟨hcut, hcut'⟩ := cutoff_open hκ hd hsign hL
  exact ⟨r, hr.le, hcut, hcut', fun _ ht ht' => small_ratio_reversal μ hκ hd hsign hL ht ht'⟩

end ICLBorel

end

/-! The original implicit coefficient A as an actual local function of σ.
Local uniqueness makes the derivatives independent of the extension away
from the chosen neighborhood. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel
open Filter

variable {L : ℝ} (μ : Law L) {κ s x u a d ρ τ : ℝ} {a₁ a₂ : ℝ → ℝ}

def coefficient (κ u a : ℝ) : Prop :=
  0 < a ∧ a = 1 - (1 - u * directM μ a u) / κ

def branch (κ u : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ᶠ z in nhds u, coefficient μ κ z (A z)

def rawM (A : ℝ → ℝ) (u : ℝ) : ℝ := directM μ (A u) u
def rawF (A : ℝ → ℝ) (x u : ℝ) : ℝ := 1 / (A u * x + u)
def rawNum (A : ℝ → ℝ) (u d ρ : ℝ) : ℝ :=
  ρ + u - u ^ 2 * rawM μ A u -
    (u-d) * (1 - 2 * u * rawM μ A u - u ^ 2 * deriv (rawM μ A) u)
def rawDen (A : ℝ → ℝ) (u d τ : ℝ) : ℝ :=
  τ - (1 - 2 * (u-d) * rawM μ A u - (u-d) ^ 2 * deriv (rawM μ A) u)
def rawQ (A : ℝ → ℝ) (u d ρ τ : ℝ) : ℝ := rawNum μ A u d ρ / rawDen μ A u d τ
def rawCost (A : ℝ → ℝ) (u d ρ τ x : ℝ) : ℝ :=
  rawQ μ A u d ρ τ * rawF A x u +
    (rawQ μ A u d ρ τ * (u-d) - u ^ 2) * deriv (rawF A x) u

theorem coefficient_eq (hs : 0 < s) (hp : 0 < σ μ κ s) :
    coefficient μ κ (σ μ κ s) (1 - h μ s / κ) := by
  refine ⟨pos_of_mul_pos_right hp hs.le, ?_⟩
  have hm : directM μ (1 - h μ s / κ) (σ μ κ s) = M μ κ s := (M_eq μ hs).symm
  rw [hm]
  unfold M
  rw [mul_div_cancel₀ _ hp.ne', sub_sub_cancel]

theorem coefficient_scale (hu : 0 < u) (ha : coefficient μ κ u a) :
    σ μ κ (u/a) = u := by
  obtain ⟨ha, he⟩ := ha
  rw [direct_avg μ ha hu, sub_sub_cancel] at he
  unfold σ
  rw [← he, div_mul_cancel₀ _ ha.ne']

theorem coefficient_unique (hκ : 0 < κ) (hu : 0 < u) {a' : ℝ}
    (ha : coefficient μ κ u a) (ha' : coefficient μ κ u a') : a = a' := by
  have hp := coefficient_scale μ hu ha
  have hp' := coefficient_scale μ hu ha'
  have hm : u/a = u/a' := by
    rcases lt_trichotomy (u/a) (u/a') with hlt | heq | hgt
    · have hlt' := (sigma_mono μ hκ (div_pos hu ha.1) (hu.trans_eq hp.symm) hlt).1
      linarith only [hlt', hp, hp']
    · exact heq
    · have hlt' := (sigma_mono μ hκ (div_pos hu ha'.1) (hu.trans_eq hp'.symm) hgt).1
      linarith only [hlt', hp, hp']
  exact (mul_left_cancel₀ hu.ne' ((div_eq_div_iff ha.1.ne' ha'.1.ne').mp hm)).symm

theorem branches_agree (hκ : 0 < κ) (hu : 0 < u)
    (h₁ : branch μ κ u a₁) (h₂ : branch μ κ u a₂) :
    a₁ =ᶠ[nhds u] a₂ := by
  exact ((lt_mem_nhds hu).and (h₁.and h₂)).mono fun _ hz =>
    coefficient_unique μ hκ hz.1 hz.2.1 hz.2.2

theorem branches_exist (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    ∃ A : ℝ → ℝ, branch μ κ (σ μ κ s) A := by
  obtain ⟨g, _, hg, _⟩ := noise_derivatives μ hκ hs hp
  refine ⟨fun z => 1 - h μ (g z) / κ, ?_⟩
  refine (hg.and (lt_mem_nhds hp)).mono ?_
  intro z hz
  have hc := coefficient_eq μ hz.1.1 (hz.2.trans_eq hz.1.2.symm)
  rw [hz.1.2] at hc
  exact hc

theorem branch_value (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    a₁ (σ μ κ s) = 1 - h μ s / κ :=
  coefficient_unique μ hκ hp hb.self_of_nhds (coefficient_eq μ hs hp)

theorem rawM_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) : rawM μ a₁ (σ μ κ s) = M μ κ s := by
  unfold rawM
  rw [branch_value μ hκ hs hp hb]
  exact (M_eq μ hs).symm

theorem rawF_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) : rawF a₁ x (σ μ κ s) = F μ κ s x := by
  unfold rawF
  rw [branch_value μ hκ hs hp hb]
  rfl

theorem direct_derivatives (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    HasDerivAt (rawM μ a₁) (M' μ κ s) (σ μ κ s) ∧
    ∀ x : ℝ, 0 ≤ x → HasDerivAt (rawF a₁ x) (F' μ κ s x) (σ μ κ s) := by
  obtain ⟨g, _, hg, _, hm, hf⟩ := noise_derivatives μ hκ hs hp
  have he : ∀ᶠ u in nhds (σ μ κ s), 0 < g u ∧ σ μ κ (g u) = u ∧
      a₁ u = 1 - h μ (g u) / κ := by
    refine (hg.and ((lt_mem_nhds hp).and hb)).mono ?_
    rintro u ⟨⟨hs', he⟩, hu, hb'⟩
    have hc := coefficient_eq μ hs' (hu.trans_eq he.symm)
    rw [he] at hc
    exact ⟨hs', he, coefficient_unique μ hκ hu hb' hc⟩
  constructor
  · apply hm.congr_of_eventuallyEq
    refine he.mono ?_
    rintro u ⟨hu, he', ha⟩
    change directM μ (a₁ u) u = M μ κ (g u)
    rw [ha, M_eq μ hu]
    unfold directM F
    simp_rw [he']
  · intro x hx
    apply (hf x hx).congr_of_eventuallyEq
    refine he.mono ?_
    rintro u ⟨_, he', ha⟩
    change 1 / (a₁ u * x + u) = F μ κ (g u) x
    unfold F
    rw [ha, he']

theorem rawDen_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    rawDen μ a₁ (σ μ κ s) d τ = qden μ κ s d τ := by
  unfold rawDen
  rw [rawM_eq μ hκ hs hp hb, (direct_derivatives μ hκ hs hp hb).1.deriv]
  rfl

theorem rawQ_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    rawQ μ a₁ (σ μ κ s) d ρ τ = q μ κ s d ρ τ := by
  unfold rawQ rawNum
  rw [rawDen_eq μ hκ hs hp hb, rawM_eq μ hκ hs hp hb, (direct_derivatives μ hκ hs hp hb).1.deriv]
  rfl

theorem rawCost_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) (hx : 0 ≤ x) :
    rawCost μ a₁ (σ μ κ s) d ρ τ x = cost μ κ s d ρ τ x := by
  unfold rawCost
  rw [rawQ_eq μ hκ hs hp hb, rawF_eq μ hκ hs hp hb, ((direct_derivatives μ hκ hs hp hb).2 x hx).deriv]
  rfl

end ICLBorel

end

/-! Spectral ordering in the original implicit variables. All comparisons
are statements about qF + (qt−σ²)F′ with derivatives in σ. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ICLBorel

variable {B : ℝ} (μ : Law B) {κ α d ρ s x z L τ : ℝ} {p : ℝ × ℝ}

/-- The fixed point is unique in the original variables. Every local positive
solution of the implicit coefficient equation gives the same cost and the
same derivatives at the selected effective noise. -/
theorem full_bridge (hκ : 0 < κ) (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    let d := δ α ρ
    (∃! p : ℝ × ℝ, solves μ κ d τ p) ∧
    ∀ p : ℝ × ℝ, solves μ κ d τ p →
      ∃ s : ℝ, 0 < s ∧ d < σ μ κ s ∧ ratio μ κ s d = τ ∧
        p.2 + d = σ μ κ s ∧ p.1 = 1 - h μ s / κ ∧
        (∃ A : ℝ → ℝ, branch μ κ (p.2+d) A) ∧
        ∀ A : ℝ → ℝ, branch μ κ (p.2+d) A →
          A (p.2+d) = p.1 ∧ 0 < rawDen μ A (p.2+d) d τ ∧
          HasDerivAt (rawM μ A) (M' μ κ s) (p.2+d) ∧
          (∀ x : ℝ, 0 ≤ x → HasDerivAt (rawF A x) (F' μ κ s x) (p.2+d)) ∧
          (∀ x : ℝ, 0 ≤ x → rawCost μ A (p.2+d) d ρ τ x = K μ κ s d ρ x) ∧
          ∀ x z : ℝ, 0 ≤ x → 0 ≤ z →
            v μ κ s d * (rawCost μ A (p.2+d) d ρ τ x - rawCost μ A (p.2+d) d ρ τ z) =
              (y s x - y s z) * (R μ κ s d ρ *
                (v μ κ s d * b μ κ s * (1 - y s x - y s z) - ε μ κ s d) - 1) := by
  let d := δ α ρ
  have hd : 0 < d := by unfold d δ; positivity
  refine ⟨unique_original μ hκ hd hτ hτ', ?_⟩
  intro p hsol
  obtain ⟨s, hs, hp, he, rfl⟩ := from_original μ hd hsol
  have hu := hd.trans hp
  have heq : (original μ κ s d).2 + d = σ μ κ s := sub_add_cancel _ _
  refine ⟨s, hs, hp, he, heq, rfl, ?_, ?_⟩
  · rw [heq]
    exact branches_exist μ hκ hs hu
  · rw [heq]
    intro A hb
    obtain ⟨hm, hf⟩ := direct_derivatives μ hκ hs hu hb
    refine ⟨branch_value μ hκ hs hu hb, ?_, hm, hf, ?_, ?_⟩
    · rw [rawDen_eq μ hκ hs hu hb]
      exact qden_pos μ hκ hs hd hp he
    · intro x hx
      rw [rawCost_eq μ hκ hs hu hb hx, cost_eq μ hκ hs hd hp he hx]
    · intro x z hx hz
      rw [rawCost_eq μ hκ hs hu hb hx, rawCost_eq μ hκ hs hu hb hz]
      exact pair_difference μ hκ hs hd hp he hx hz

/-- Decreasing cost for every positive solution and every local branch. -/
theorem original_short (hκ : 0 < κ) (hα : 0 < α) (hα' : α ≤ 2) (hρ : 0 ≤ ρ)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    let d := δ α ρ
    ∃! p : ℝ × ℝ, solves μ κ d τ p ∧ (∃ A : ℝ → ℝ, branch μ κ (p.2+d) A) ∧
      ∀ A : ℝ → ℝ, branch μ κ (p.2+d) A →
        StrictAntiOn (rawCost μ A (p.2+d) d ρ τ) (Set.Ici (0:ℝ)) := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  obtain ⟨huniq,hbridge⟩ := full_bridge μ hκ hα hρ hτ hτ'
  obtain ⟨p,hp⟩ := huniq.exists
  obtain ⟨s,hs,hu,_,_,_,ha,hb⟩ := hbridge p hp
  have hanti := short_context μ hκ hα hα' hρ hs (below_kappa μ hκ hs (hd.trans hu)) hu
  refine ⟨p, ⟨hp, ha, ?_⟩, fun _ h => huniq.unique h.1 hp⟩
  intro A hA z hz x hx hzx
  have hc := (hb A hA).2.2.2.2.1
  rw [hc z hz, hc x hx]
  exact hanti hz hx hzx

/-- For every sufficiently noisy long context, a positive explicit upper
endpoint for the interval on which all directions reverse. -/
theorem original_reversal (hκ : 0 < κ) (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hr : 1 + 2 * δ α ρ < ρ) (hL : 0 ≤ L)
    (hτ : 0 < τ) (hτ' : τ ≤ cutoff κ (δ α ρ) ρ L) :
    let d := δ α ρ
    ∃! p : ℝ × ℝ, solves μ κ d τ p ∧ (∃ A : ℝ → ℝ, branch μ κ (p.2+d) A) ∧
      ∀ A : ℝ → ℝ, branch μ κ (p.2+d) A →
        StrictMonoOn (rawCost μ A (p.2+d) d ρ τ) (Set.Icc (0:ℝ) L) := by
  have hd : 0 < δ α ρ := by unfold δ; positivity
  have ht := hτ'.trans_lt (cutoff_open hκ hd hr hL).2
  obtain ⟨s,hs,hp,he,hmono⟩ := (small_ratio_reversal μ hκ hd hr hL hτ hτ').exists
  have hu := hd.trans hp
  have hsol := as_original μ hs hd hp he
  refine ⟨original μ κ s (δ α ρ), ⟨hsol, ?_, ?_⟩, fun _ h =>
    (unique_original μ hκ hd hτ ht).unique h.1 hsol⟩
  · dsimp only [original, tEff]
    rw [sub_add_cancel]
    exact branches_exist μ hκ hs hu
  · dsimp only [original, tEff]
    rw [sub_add_cancel]
    intro A hA z hz x hx hzx
    rw [rawCost_eq μ hκ hs hu hA hz.1, rawCost_eq μ hκ hs hu hA hx.1]
    exact hmono hz hx hzx

/-- Sharp context threshold in the original deterministic cost. No expansion
and no assumption about the number or spacing of eigenvalues enter. -/
theorem context_threshold (hκ : 0 < κ) (hα : 0 < α) (hL : 0 < L) :
    2 < α ↔
      ∃ ρ τ : ℝ, 0 ≤ ρ ∧ 0 < τ ∧ τ < 1 ∧
        ∃ (p : ℝ × ℝ) (A : ℝ → ℝ), solves μ κ (δ α ρ) τ p ∧
          branch μ κ (p.2+δ α ρ) A ∧
          StrictMonoOn (rawCost μ A (p.2+δ α ρ) (δ α ρ) ρ τ) (Set.Icc (0:ℝ) L) := by
  constructor
  · intro ha
    let r := (α+2)/(α-2) + 1
    have ha' : 0 < α-2 := by linarith
    have hr : 0 ≤ r := by unfold r; positivity
    have hd : 0 < δ α r := by unfold δ; positivity
    have hsign : 1 + 2 * δ α r < r := by
      have hm : α+2 < r * (α-2) := (div_lt_iff₀ ha').mp (by unfold r; linarith)
      unfold δ
      apply lt_of_mul_lt_mul_right _ hα.le
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hα.ne']
      linarith only [hm]
    obtain ⟨ht, ht'⟩ := cutoff_open hκ hd hsign hL.le
    obtain ⟨p,hp,⟨A,hA⟩,hmono⟩ :=
      (original_reversal μ hκ hα hr hsign hL.le ht le_rfl).exists
    exact ⟨r, _, hr, ht, ht', p, A, hp, hA, hmono A hA⟩
  · rintro ⟨r, t, hr, ht, ht', p, A, hp, hA, hmono⟩
    by_contra hn
    obtain ⟨p', hp', _, hanti⟩ := (original_short μ hκ hα (le_of_not_gt hn) hr ht ht').exists
    have hd : 0 < δ α r := by unfold δ; positivity
    obtain rfl := (unique_original μ hκ hd ht ht').unique hp' hp
    have hlt := hmono ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩ hL
    exact hlt.asymm (hanti A hA (show (0:ℝ) ∈ Set.Ici 0 from Set.self_mem_Ici) hL.le hL)

end ICLBorel
