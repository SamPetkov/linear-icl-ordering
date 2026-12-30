import Alignment.BorelOriginal

/-! Finite-ratio reversal and the reflected-test risk gap for arbitrary
Borel laws of mean one supported in [0,2]. Subscript 8 denotes
the specialization α = 8, ρ = 3 of the general resolvent formula. -/
noncomputable section
open MeasureTheory Filter Set
namespace ICLBorel

variable (μ : Law 2)

def ε₈ (κ s : ℝ) : ℝ := (1/2) / σ μ κ s
def v₈ (κ s : ℝ) : ℝ := 1 - ε₈ μ κ s
def ratio₈ (κ s : ℝ) : ℝ := 1 - v₈ μ κ s * (1 - h μ s)
def den₈ (κ s : ℝ) : ℝ :=
  (1/2) * (1 - h μ s) + (σ μ κ s - 1/2) * b μ κ s * θ μ s
def R₈ (κ s : ℝ) : ℝ := (3 + (1/2) * (2 * h μ s - 1)) / den₈ μ κ s
def K₈ (κ s x : ℝ) : ℝ :=
  (1 - y s x) * (1 + ε₈ μ κ s * R₈ μ κ s + v₈ μ κ s * b μ κ s * R₈ μ κ s * y s x)
    / v₈ μ κ s

variable {κ s x z : ℝ}

theorem moments₈ (hs : 0 < s) :
    0 ≤ h₂ μ s ∧ h₂ μ s ≤ h μ s ∧ h μ s < 1 ∧ 1 ≤ (s+2) * h μ s ∧ s * h μ s ≤ 1 := by
  obtain ⟨hl, hm, hu, hb⟩ := moments μ hs
  exact ⟨hl, hm, hu, moment_lower μ hs, hb⟩

theorem scale_bounds (hκ : 1 ≤ κ) (hs : 0 < s) :
    0 < σ μ κ s ∧ σ μ κ s ≤ s ∧ h μ s ≤ ratio₈ μ κ s := by
  obtain ⟨h0, hh, hu, _, _⟩ := moments₈ μ hs
  have hk : 0 < κ := by linarith
  have ha := (div_lt_one hk).mpr (hu.trans_le hκ)
  have hd := div_nonneg (h0.trans hh) hk.le
  have hσ : 0 < σ μ κ s := mul_pos hs (sub_pos.mpr ha)
  have he : 0 ≤ ε₈ μ κ s := div_nonneg (by norm_num) hσ.le
  refine ⟨hσ, mul_le_of_le_one_right hs.le (by linarith), ?_⟩
  unfold ratio₈ v₈
  nlinarith only [mul_nonneg he (sub_nonneg.mpr hu.le)]

theorem s_lower (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16) :
    14 ≤ s := by
  have h := (scale_bounds μ hκ hs).2.2.trans ht
  have h' := (moments₈ μ hs).2.2.2.1
  linarith only [h', mul_le_mul_of_nonneg_left h (show 0 ≤ s+2 by positivity)]

theorem sigma_lower (hκ : 1 ≤ κ) (hs : 14 ≤ s) : s / 2 ≤ σ μ κ s ∧ 1/2 < σ μ κ s := by
  have hsp : 0 < s := by linarith
  have hk : 0 < κ := by linarith
  obtain ⟨h0, hh, _, _, h1⟩ := moments₈ μ hsp
  have hm : h μ s ≤ 1/2 := by nlinarith only [h1, mul_le_mul_of_nonneg_right hs (h0.trans hh)]
  have hd : h μ s / κ ≤ 1/2 := (div_le_iff₀ hk).mpr (by linarith)
  have hlow : s / 2 ≤ σ μ κ s := by
    unfold σ
    nlinarith only [mul_le_mul_of_nonneg_left hd hsp.le]
  exact ⟨hlow, by linarith⟩

theorem bounds (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16) :
    15/16 ≤ b μ κ s ∧ b μ κ s ≤ 1 ∧ ε₈ μ κ s ≤ 1/25 ∧
    0 < den₈ μ κ s ∧ 5/3 ≤ R₈ μ κ s := by
  obtain ⟨h0, hh, _, _, h1⟩ := moments₈ μ hs
  obtain ⟨hp, hσ, ht'⟩ := scale_bounds μ hκ hs
  have hs' := s_lower μ hκ hs ht
  have hu := ht'.trans ht
  have hk : 0 < κ := by linarith
  have hd : 0 < κ - h₂ μ s := by linarith
  have hb : 15/16 ≤ b μ κ s := (le_div_iff₀ hd).mpr (by linarith)
  have hb' : b μ κ s ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : ε₈ μ κ s ≤ 1/25 := by
    have hc : h μ s / κ ≤ 1/16 := (div_le_iff₀ hk).mpr (by linarith)
    have hv := mul_le_mul hs' (show (15:ℝ)/16 ≤ 1 - h μ s / κ by linarith)
      (by norm_num) hs.le
    apply (div_le_iff₀ hp).mpr
    unfold σ
    linarith only [hv]
  have htpos := sub_pos.mpr (sigma_lower μ hκ hs').2
  have hθ : 0 ≤ θ μ s := sub_nonneg.mpr hh
  have hb0 : 0 ≤ b μ κ s := by linarith
  have hδ : 0 < (1/2) * (1 - h μ s) := by linarith
  have hden : 0 < den₈ μ κ s :=
    add_pos_of_pos_of_nonneg hδ (mul_nonneg (mul_nonneg htpos.le hb0) hθ)
  have hterm : (σ μ κ s - 1/2) * b μ κ s * θ μ s ≤ 1 := by
    apply le_trans _ h1
    apply mul_le_mul _ (show θ μ s ≤ h μ s by unfold θ; linarith) hθ hs.le
    exact (mul_le_of_le_one_right htpos.le hb').trans (by linarith)
  refine ⟨hb, hb', he, hden, (le_div_iff₀ hden).mpr ?_⟩
  unfold den₈
  linarith only [hterm, h0, hh]

theorem y_eighth (hs : 14 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    y s x ≤ 1/8 := by
  apply (div_le_iff₀ (show 0 < s + x by linarith)).mpr
  linarith

theorem slope_lower (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 2) :
    (7/120) * (y s x - y s z) ≤ v₈ μ κ s * (K₈ μ κ s x - K₈ μ κ s z) := by
  obtain ⟨hb, _, he, _, hR⟩ := bounds μ hκ hs ht
  have hs' := s_lower μ hκ hs ht
  have hv : 24/25 ≤ v₈ μ κ s := by unfold v₈; linarith
  have hvp : 0 < v₈ μ κ s := by linarith
  have hx' := y_eighth hs' (hz.trans hzx) hx
  have hz' := y_eighth hs' hz (hzx.trans hx)
  have hy : 0 ≤ y s x - y s z := by
    rcases hzx.eq_or_lt with heq | hlt
    · simpa only [heq, sub_self] using le_refl (0:ℝ)
    · exact (sub_pos.mpr (y_lt hs hz hlt)).le
  have hprod := mul_le_mul hv hb (by norm_num) hvp.le
  have hsum : 3/4 ≤ 1 - y s x - y s z := by linarith only [hx', hz']
  have hinner : 127/200 ≤ v₈ μ κ s * b μ κ s * (1 - y s x - y s z) - ε₈ μ κ s := by
    have hh := mul_le_mul hprod hsum (by norm_num) ((by norm_num : (0:ℝ) ≤ 24/25 * (15/16)).trans hprod)
    linarith only [hh, he]
  have hmain := mul_le_mul hinner hR (by norm_num) ((by norm_num : (0:ℝ) ≤ 127/200).trans hinner)
  apply le_trans (b := ((v₈ μ κ s * b μ κ s * (1 - y s x - y s z) - ε₈ μ κ s) *
    R₈ μ κ s - 1) * (y s x - y s z)) (mul_le_mul_of_nonneg_right (by linarith only [hmain]) hy)
  apply le_of_eq
  unfold K₈
  rw [mul_sub (v₈ μ κ s) (_ / _) (_ / _), mul_div_cancel₀ _ hvp.ne', mul_div_cancel₀ _ hvp.ne']
  ring

theorem strict_order (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16) :
    StrictMonoOn (K₈ μ κ s) (Set.Icc (0:ℝ) 2) := by
  intro z hz x hx hzx
  have hv : 0 < v₈ μ κ s := by
    unfold v₈
    linarith only [(bounds μ hκ hs ht).2.2.1]
  have hy := sub_pos.mpr (y_lt hs hz.1 hzx)
  have hlt := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 7/120) hy)
    (slope_lower μ hκ hs ht hz.1 hzx.le hx.2)
  exact sub_pos.mp (pos_of_mul_pos_right hlt hv.le)

/-- The lower bound, including strict positivity, for every admissible scale. -/
theorem finite_ratio (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16)
    (hz : 0 ≤ z) (hzx : z < x) (hx : x ≤ 2) :
    0 < (7/120) * (y s x - y s z) ∧
    (7/120) * (y s x - y s z) ≤ v₈ μ κ s * (K₈ μ κ s x - K₈ μ κ s z) :=
  ⟨mul_pos (by norm_num) (sub_pos.mpr (y_lt hs hz hzx)), slope_lower μ hκ hs ht hz hzx.le hx⟩

theorem ratio_bounds (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16) :
    0 < ratio₈ μ κ s ∧ ratio₈ μ κ s * s ≤ 23 / 15 := by
  obtain ⟨h0, hh, _, h1, h2⟩ := moments₈ μ hs
  obtain ⟨hσ, _, hlu⟩ := scale_bounds μ hκ hs
  have hn := h0.trans hh
  have hk : 0 < κ := by linarith
  have he : 0 ≤ ε₈ μ κ s := div_nonneg (by norm_num) hσ.le
  have ha : h μ s / κ ≤ 1/16 := (div_le_iff₀ hk).mpr (by linarith)
  have he' : ε₈ μ κ s * s ≤ 8 / 15 := by
    unfold ε₈
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
    unfold σ
    linarith only [mul_le_mul_of_nonneg_left ha hs.le]
  have ht' : ratio₈ μ κ s ≤ h μ s + ε₈ μ κ s := by
    unfold ratio₈ v₈
    linarith only [mul_nonneg he hn]
  have hpos : 0 < h μ s :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) h1) (by positivity)
  exact ⟨hpos.trans_le hlu, by linarith only [mul_le_mul_of_nonneg_right ht' hs.le, h2, he']⟩

theorem linear_lower (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 2) :
    (343/11776) * ratio₈ μ κ s * (x-z) ≤ K₈ μ κ s x - K₈ μ κ s z := by
  have hx0 := hz.trans hzx
  have hs' := s_lower μ hκ hs ht
  obtain ⟨ht0, hu⟩ := ratio_bounds μ hκ hs ht
  have hprod : (s+x)*(s+z) ≤ (8/7*s)*(8/7*s) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have bound : ratio₈ μ κ s * ((s+x)*(s+z)) ≤ 23/15 * (64/49) * s := by
    apply le_trans (mul_le_mul_of_nonneg_left hprod ht0.le)
    linarith only [mul_le_mul_of_nonneg_right hu hs.le]
  have eq : (y s x - y s z) * ((s+x)*(s+z)) = (x-z)*s := by
    unfold y
    have hxp : 0 < s + x := by positivity
    have hzp : 0 < s + z := by positivity
    field_simp
    ring
  have hmain : (343/11776) * ratio₈ μ κ s * (x-z) ≤ 7/120 * (y s x - y s z) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (s+x)*(s+z) by positivity)
    linarith only [eq, mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hzx)]
  refine hmain.trans ((slope_lower μ hκ hs ht hz hzx hx).trans ?_)
  have hv : v₈ μ κ s ≤ 1 := by
    have hσ := (scale_bounds μ hκ hs).1
    exact sub_le_self _ (div_nonneg (by norm_num) hσ.le)
  exact mul_le_of_le_one_left (sub_nonneg.mpr
    ((strict_order μ hκ hs ht).monotoneOn ⟨hz, hzx.trans hx⟩ ⟨hx0, hx⟩ hzx)) hv


theorem pointwise_gap (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16)
    (hx : 0 ≤ x) (hx' : x ≤ 2) :
    343/5888 * ratio₈ μ κ s * (x-1)^2 ≤ 2 * (x-1) * (K₈ μ κ s x - K₈ μ κ s 1) := by
  rcases le_total 1 x with hl | hr
  · have hb := linear_lower μ hκ hs ht (by norm_num : (0:ℝ) ≤ 1) hl hx'
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]
  · have hb := linear_lower μ hκ hs ht hx hr (by norm_num : (1:ℝ) ≤ 2)
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr)]

theorem int_on_support {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 2)) : Integrable f μ.dist := by
  have hh : IntegrableOn f (Icc 0 2) μ.dist := hf.integrableOn_compact isCompact_Icc
  have hmem : ∀ᵐ x ∂μ.dist, x ∈ Icc 0 2 := μ.support
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hh

theorem K₈_continuous (κ : ℝ) (hs : 0 < s) :
    ContinuousOn (K₈ μ κ s) (Icc (0:ℝ) 2) := by
  have hy : ContinuousOn (y s) (Icc (0:ℝ) 2) := by
    refine continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    exact (add_pos_of_pos_of_nonneg hs hx.1).ne'
  unfold K₈
  exact ((continuousOn_const.sub hy).mul
    (continuousOn_const.add (continuousOn_const.mul hy))).div_const _

/-- Write each expected error separately. Centering at K(1) cancels
exactly because the law has mean one. -/
theorem reflected_gap (hκ : 1 ≤ κ) (hs : 0 < s) (ht : ratio₈ μ κ s ≤ 1/16) :
    343/5888 * ratio₈ μ κ s * (∫ x, (x-1)^2 ∂μ.dist) ≤
      (∫ x, x * K₈ μ κ s x ∂μ.dist) - ∫ x, (2-x) * K₈ μ κ s x ∂μ.dist := by
  have hk := K₈_continuous μ κ hs
  have hi : Integrable (fun x => x * K₈ μ κ s x) μ.dist := int_on_support μ (continuousOn_id.mul hk)
  have hj : Integrable (fun x => (2-x) * K₈ μ κ s x) μ.dist :=
    int_on_support μ ((continuousOn_const.sub continuousOn_id).mul hk)
  have hz : Integrable (fun x => (x-1) * (2 * K₈ μ κ s 1)) μ.dist :=
    ((int_x μ).sub (integrable_const 1)).mul_const _
  have hc : (∫ x, (x-1) * (2 * K₈ μ κ s 1) ∂μ.dist) = 0 := by
    rw [integral_mul_const, integral_sub (int_x μ) (integrable_const _)]
    simp [μ.mean]
  have hi' : Integrable (fun x => (x-1)^2) μ.dist :=
    int_on_support μ ((continuousOn_id.sub continuousOn_const).pow 2)
  have hij : Integrable (fun x => x * K₈ μ κ s x - (2-x) * K₈ μ κ s x) μ.dist := hi.sub hj
  rw [← integral_const_mul, ← integral_sub hi hj,
      ← sub_zero (∫ x, x * K₈ μ κ s x - (2-x) * K₈ μ κ s x ∂μ.dist),
      ← hc, ← integral_sub hij hz]
  apply integral_mono_ae (hi'.const_mul _) (hij.sub hz)
  filter_upwards [μ.support] with x hx
  simp only [Pi.sub_apply]
  linarith only [pointwise_gap μ hκ hs ht hx.1 hx.2]

theorem cost₈_eq {τ : ℝ} (hκ : 1 ≤ κ) (hs : 0 < s) (hp : 1/2 < σ μ κ s)
    (he : ratio₈ μ κ s = τ) (hx : 0 ≤ x) :
    cost μ κ s (δ 8 3) 3 τ x = K₈ μ κ s x := by
  rw [show δ 8 3 = 1/2 by norm_num [δ]]
  exact cost_eq μ (by linarith : 0 < κ) hs (by norm_num : (0:ℝ) < 1/2) hp he hx

/-- Combined statement in the original directional cost, with no supplied
solution, moment bound, derivative identity or comparison as a hypothesis. -/
theorem finite_ratio_borel {τ : ℝ} (hκ : 1 ≤ κ) (hτ : 0 < τ) (hτ' : τ ≤ 1/16) :
    ∃! s : ℝ, 0 < s ∧ δ 8 3 < σ μ κ s ∧ ratio μ κ s (δ 8 3) = τ ∧
      (∀ z x : ℝ, 0 ≤ z → z < x → x ≤ 2 →
        0 < (7/120) * (y s x - y s z) ∧ (7/120) * (y s x - y s z) ≤
          v μ κ s (δ 8 3) * (cost μ κ s (δ 8 3) 3 τ x - cost μ κ s (δ 8 3) 3 τ z)) ∧
      343/5888 * τ * (∫ x, (x-1)^2 ∂μ.dist) ≤
        (∫ x, x * cost μ κ s (δ 8 3) 3 τ x ∂μ.dist) -
          ∫ x, (2-x) * cost μ κ s (δ 8 3) 3 τ x ∂μ.dist := by
  have hd : δ 8 3 = 1/2 := by norm_num [δ]
  obtain ⟨s, ⟨hs,hp,he⟩,hu⟩ := unique_scale μ (by linarith : 0 < κ)
    (show 0 < δ 8 3 by rw [hd]; norm_num) hτ (by linarith)
  refine ⟨s, ⟨hs,hp,he,?_,?_⟩, fun _ h => hu _ ⟨h.1,h.2.1,h.2.2.1⟩⟩
  · intro z x hz hzx hx
    rw [hd] at hp he
    have hc {w : ℝ} (hw : 0 ≤ w) := cost₈_eq μ hκ hs hp (τ:=τ) he hw
    rw [hc (hz.trans hzx.le), hc hz, hd]
    exact finite_ratio μ hκ hs (he.trans_le hτ') hz hzx hx
  · rw [hd] at hp he
    have hc {w : ℝ} (hw : 0 ≤ w) := cost₈_eq μ hκ hs hp (τ:=τ) he hw
    have hi : ∀ a : ℝ → ℝ, (∫ x, a x * cost μ κ s (δ 8 3) 3 τ x ∂μ.dist) =
        ∫ x, a x * K₈ μ κ s x ∂μ.dist :=
      fun a => integral_congr_ae (μ.support.mono fun x hx => congrArg (a x * ·) (hc hx.1))
    rw [hi (fun x => x), hi (fun x => 2-x), ← he]
    exact reflected_gap μ hκ hs (he.trans_le hτ')

/-- A nonconstant spectrum has a strictly positive centered second moment. -/
theorem variance_pos (hn : ¬ (∀ᵐ x ∂μ.dist, x = 1)) :
    0 < ∫ x, (x-1)^2 ∂μ.dist := by
  have hi : Integrable (fun x => (x-1)^2) μ.dist :=
    int_on_support μ ((continuousOn_id.sub continuousOn_const).pow 2)
  have hnn : 0 ≤ (fun x : ℝ => (x-1)^2) := fun _ => sq_nonneg _
  refine (integral_nonneg hnn).lt_of_ne ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg hnn hi).mp he.symm
  apply hn
  filter_upwards [hz] with x hx
  change (x-1)^2 = 0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Strict risk comparison in the original derivative-based formula. -/
theorem reflected_strict {τ : ℝ} (hκ : 1 ≤ κ) (hτ : 0 < τ) (hτ' : τ ≤ 1/16)
    (hn : ¬ (∀ᵐ x ∂μ.dist, x = 1)) :
    let d := δ 8 3
    ∃! p : ℝ × ℝ, solves μ κ d τ p ∧ (∃ A, branch μ κ (p.2+d) A) ∧
      ∀ A, branch μ κ (p.2+d) A →
        (∫ x, (2-x) * rawCost μ A (p.2+d) d 3 τ x ∂μ.dist) <
          ∫ x, x * rawCost μ A (p.2+d) d 3 τ x ∂μ.dist := by
  have hk : 0 < κ := by linarith
  have hd : 0 < δ 8 3 := by norm_num [δ]
  obtain ⟨s, ⟨hs,hp,he,_,hg⟩, _⟩ := finite_ratio_borel μ hκ hτ hτ'
  have hu := hd.trans hp
  have hsol := as_original μ hs hd hp he
  refine ⟨original μ κ s (δ 8 3), ⟨hsol, ?_, ?_⟩, fun _ h =>
    (unique_original μ hk hd hτ (by linarith)).unique h.1 hsol⟩
  · dsimp only [original, tEff]
    rw [sub_add_cancel]
    exact branches_exist μ hk hs hu
  · dsimp only [original, tEff]
    rw [sub_add_cancel]
    intro A hA
    have hi (a : ℝ → ℝ) :
        (∫ x, a x * rawCost μ A (σ μ κ s) (δ 8 3) 3 τ x ∂μ.dist) =
          ∫ x, a x * cost μ κ s (δ 8 3) 3 τ x ∂μ.dist := by
      apply integral_congr_ae
      filter_upwards [μ.support] with x hx
      exact congrArg (a x * ·) (rawCost_eq μ hk hs hu hA hx.1)
    rw [hi (fun x => 2-x), hi (fun x => x)]
    exact sub_pos.mp (lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num : (0:ℝ) < 343/5888) hτ) (variance_pos μ hn)) hg)

end ICLBorel
