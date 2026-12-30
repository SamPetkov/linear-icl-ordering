import Alignment.BoundaryExamples

/-! Section 7. Along the fixed-ratio curve, the bottom two costs cross
on both sides of ρ = 2/3. At κ = 1 noise is explicit in the scale, so
the intermediate value theorem applies in s without inverting a map. -/

noncomputable section
namespace ICLShort.BoundaryExamples

/-- Noise level associated to a scale at κ = 1, α = 80, τ = 9/16. -/
def curveNoise (s : ℝ) : ℝ := 80 * (s * (9/16 - h simple s)) - 1

/-- Difference of the bottom two costs on this curve. -/
def bottomGap (s : ℝ) : ℝ :=
  K simple 1 s (δ 80 (curveNoise s)) (curveNoise s) (2/3) -
  K simple 1 s (δ 80 (curveNoise s)) (curveNoise s) (2/9)

variable {s t l r : ℝ}

private theorem sigma_pos (hs : 0 < s) : 0 < σ simple 1 s := by
  rw [σ, div_one]
  exact mul_pos hs (sub_pos.mpr (moments simple hs).2.2.1)

private theorem delta_eq (s : ℝ) :
    δ 80 (curveNoise s) = s * (9/16 - h simple s) := by
  unfold δ curveNoise
  ring

private theorem ratio_eq (hs : 0 < s) (d : ℝ) :
    ratio simple 1 s d = h simple s + d / s := by
  have hh := sub_pos.mpr (moments simple hs).2.2.1
  unfold ratio ε σ
  rw [div_one]
  field_simp
  ring

theorem curveNoise_scale (hs : 0 < s) :
    δ 80 (curveNoise s) < σ simple 1 s ∧
    ratio simple 1 s (δ 80 (curveNoise s)) = 9/16 := by
  rw [delta_eq]
  constructor
  · rw [σ, div_one]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by norm_num : (9:ℝ)/16 < 1) _) hs
  · rw [ratio_eq hs, mul_div_cancel_left₀ _ hs.ne']
    ring

private theorem h_lt (hs : 0 < s) (hr : 0 ≤ curveNoise s) : h simple s < 9/16 := by
  have hd : 0 < δ 80 (curveNoise s) := by unfold δ; positivity
  rw [delta_eq] at hd
  exact sub_pos.mp (pos_of_mul_pos_right hd hs.le)

theorem curveNoise_strict (hs : 0 < s) (hr : 0 ≤ curveNoise s) (hst : s < t) :
    curveNoise s < curveNoise t := by
  have hh := (sigma_mono simple (by norm_num : (0:ℝ) < 1) hs (sigma_pos hs) hst).2
  unfold curveNoise
  apply sub_lt_sub_right
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ) < 80)
  exact (mul_lt_mul_of_pos_right hst (sub_pos.mpr (h_lt hs hr))).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (hs.trans hst).le)

private theorem den_lower (hs : 0 < s) (hr : 0 ≤ curveNoise s) :
    0 < δ 80 (curveNoise s) * (1 - h simple s) ∧
    δ 80 (curveNoise s) * (1 - h simple s) ≤ den simple 1 s (δ 80 (curveNoise s)) := by
  obtain ⟨_, hh, ha, _⟩ := moments simple hs
  obtain ⟨hb, hb', _⟩ := b_bounds simple (by norm_num : (0:ℝ) < 1) hs ha
  have hd : 0 < δ 80 (curveNoise s) := by unfold δ; positivity
  exact ⟨mul_pos hd (sub_pos.mpr ha), le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (curveNoise_scale hs).1.le)
      (hb.trans_le hb').le) (sub_nonneg.mpr hh))⟩

private theorem eps_lt (hs : 0 < s) : ε simple 1 s (δ 80 (curveNoise s)) < 1 :=
  (div_lt_one (sigma_pos hs)).mpr (curveNoise_scale hs).1

theorem continuous_bottomGap (hl : 0 < l) (hr : 0 ≤ curveNoise l) :
    ContinuousOn bottomGap (Set.Icc l r) := by
  have pos (s : ℝ) (hs : s ∈ Set.Icc l r) := hl.trans_le hs.1
  have noise (s : ℝ) (hs : s ∈ Set.Icc l r) : 0 ≤ curveNoise s := by
    rcases hs.1.eq_or_lt with he | hlt
    · exact he ▸ hr
    · exact hr.trans (curveNoise_strict hl hr hlt).le
  have c (z : ℝ) : ContinuousOn (fun _ : ℝ => z) (Set.Icc l r) := continuousOn_const
  have cs : ContinuousOn (fun s : ℝ => s) (Set.Icc l r) := continuousOn_id
  have cy (x : ℝ) (hx : 0 ≤ x) :
      ContinuousOn (fun s => y s x) (Set.Icc l r) :=
    (c x).div (cs.add (c x)) fun s hs => (add_pos_of_pos_of_nonneg (pos s hs) hx).ne'
  have ch := continuous_h simple (r := r) hl
  have ch₂ : ContinuousOn (h₂ simple) (Set.Icc l r) := by
    unfold h₂
    simp only [pow_two]
    apply continuousOn_finsetSum
    intro i _
    exact (c _).mul ((cy _ (simple.hx i)).mul (cy _ (simple.hx i)))
  have cn : ContinuousOn curveNoise (Set.Icc l r) :=
    ((c 80).mul (cs.mul ((c (9/16)).sub ch))).sub (c 1)
  have cd : ContinuousOn (fun s => δ 80 (curveNoise s)) (Set.Icc l r) :=
    ((c 1).add cn).div_const 80
  have cb : ContinuousOn (b simple 1) (Set.Icc l r) := by
    refine ((c 1).sub ch).div ((c 1).sub ch₂) ?_
    intro s hs
    obtain ⟨_, hh, ha, _⟩ := moments simple (pos s hs)
    exact (sub_pos.mpr (hh.trans_lt ha)).ne'
  have cσ := continuous_sigma simple (κ := 1) (r := r) hl
  have ce : ContinuousOn (fun s => ε simple 1 s (δ 80 (curveNoise s))) (Set.Icc l r) :=
    cd.div cσ fun s hs => (sigma_pos (pos s hs)).ne'
  have cv := (c 1).sub ce
  have cden : ContinuousOn (fun s => den simple 1 s (δ 80 (curveNoise s))) (Set.Icc l r) :=
    (cd.mul ((c 1).sub ch)).add (((cσ.sub cd).mul cb).mul (ch.sub ch₂))
  have cR : ContinuousOn (fun s => R simple 1 s (δ 80 (curveNoise s)) (curveNoise s))
      (Set.Icc l r) := by
    refine (cn.add (cd.mul (((c 2).mul ch).sub (c 1)))).div cden ?_
    intro s hs
    obtain ⟨hp, hle⟩ := den_lower (pos s hs) (noise s hs)
    exact (hp.trans_le hle).ne'
  have cK (x : ℝ) (hx : 0 ≤ x) :
      ContinuousOn (fun s => K simple 1 s (δ 80 (curveNoise s)) (curveNoise s) x)
        (Set.Icc l r) := by
    have cx := cy x hx
    exact (((c 1).sub cx).mul (((c 1).add (ce.mul cR)).add
      (((cv.mul cb).mul cR).mul cx))).div cv fun s hs => (sub_pos.mpr (eps_lt (pos s hs))).ne'
  exact (cK _ (by norm_num : (0:ℝ) ≤ 2/3)).sub (cK _ (by norm_num : (0:ℝ) ≤ 2/9))

theorem curveNoise_mid : curveNoise (2/3) = 2/3 := by
  norm_num [curveNoise, simple_moments.1]

theorem bottomGap_mid : 0 < bottomGap (2/3) := by
  rw [bottomGap, curveNoise_mid, simple_gaps.1]
  norm_num

theorem curveNoise_right : curveNoise 2 = 285/7 := by
  norm_num [curveNoise, h, simple, y, Fin.sum_univ_four]

theorem bottomGap_right : bottomGap 2 < 0 := by
  have hm : h simple 2 = 169/560 ∧ h₂ simple 2 = 8821/78400 := by
    norm_num [h, h₂, simple, y, Fin.sum_univ_four]
  rw [bottomGap, curveNoise_right]
  norm_num [K, ε, δ, σ, R, den, b, θ, y, hm.1, hm.2]

theorem curveNoise_zero_scale : ∃ l : ℝ, 0 < l ∧ l < 2/3 ∧ curveNoise l = 0 := by
  obtain ⟨l, ⟨hl, _, he⟩, _⟩ := unique_scale simple (κ := 1) (d := δ 80 0)
    (τ := 9/16) (by norm_num) (by norm_num [δ]) (by norm_num) (by norm_num)
  have hn : curveNoise l = 0 := by
    rw [ratio_eq hl, δ] at he
    field_simp at he
    unfold curveNoise
    linarith only [he]
  refine ⟨l, hl, ?_, hn⟩
  rcases lt_trichotomy l (2/3) with hlt | heq | hgt
  · exact hlt
  · rw [heq, curveNoise_mid] at hn
    norm_num at hn
  · have hh := curveNoise_strict (by norm_num : (0:ℝ) < 2/3)
      (by rw [curveNoise_mid]; norm_num) hgt
    rw [curveNoise_mid, hn] at hh
    norm_num at hh

/-- At zero noise the response is positive but too small to reverse the pair. -/
theorem bottomGap_zero_noise (hs : 0 < s) (hm : s < 2/3) (hn : curveNoise s = 0) :
    bottomGap s < 0 := by
  have hr := hn.ge
  obtain ⟨hpos, hle⟩ := den_lower hs hr
  have hd : 0 < δ 80 (curveNoise s) := by unfold δ; positivity
  have hlo := (sigma_mono simple (by norm_num : (0:ℝ) < 1) hs (sigma_pos hs) hm).2
  rw [simple_moments.1] at hlo
  have hhi := h_lt hs hr
  have hR : 0 < R simple 1 s (δ 80 (curveNoise s)) (curveNoise s) ∧
      R simple 1 s (δ 80 (curveNoise s)) (curveNoise s) < 1 := by
    unfold R
    refine ⟨div_pos (add_pos_of_nonneg_of_pos hr (mul_pos hd ?_)) (hpos.trans_le hle),
      (div_lt_one (hpos.trans_le hle)).mpr ?_⟩
    · linarith only [hlo]
    · have hlt : 2 * h simple s - 1 < 1 - h simple s := by linarith only [hhi]
      exact lt_of_lt_of_le (by linarith only [hn, mul_lt_mul_of_pos_left hlt hd]) hle
  obtain ⟨hb0, hb, hb'⟩ := b_bounds simple (by norm_num : (0:ℝ) < 1) hs (moments simple hs).2.2.1
  have he : 0 < ε simple 1 s (δ 80 (curveNoise s)) := div_pos hd (sigma_pos hs)
  have hv := sub_pos.mpr (eps_lt hs)
  have hB : (1 - ε simple 1 s (δ 80 (curveNoise s))) * b simple 1 s *
      (1 - y s (2/3) - y s (2/9)) - ε simple 1 s (δ 80 (curveNoise s)) ≤ 1 := by
    have hy : 1 - y s (2/3) - y s (2/9) ≤ 1 := by
      exact (sub_le_self _ (y_bounds hs (by norm_num : (0:ℝ) ≤ 2/9)).1).trans
        (sub_le_self _ (y_bounds hs (by norm_num : (0:ℝ) ≤ 2/3)).1)
    exact (sub_le_self _ he.le).trans ((mul_le_of_le_one_right
      (mul_pos hv (hb0.trans_le hb)).le hy).trans
      ((mul_le_of_le_one_right hv.le hb').trans (sub_le_self _ he.le)))
  have hh := (mul_le_of_le_one_left hR.1.le hB).trans_lt hR.2
  have hy := y_lt hs (by norm_num : (0:ℝ) ≤ 2/9) (by norm_num : (2:ℝ)/9 < 2/3)
  unfold bottomGap K
  apply sub_neg.mpr
  apply (div_lt_div_iff_of_pos_right hv).mpr
  linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr hy)]

private theorem tie_at (hs : 0 < s) (hr : 0 < curveNoise s) (hg : bottomGap s = 0) :
    ∃! t : ℝ, 0 < t ∧ δ 80 (curveNoise s) < σ simple 1 t ∧
      ratio simple 1 t (δ 80 (curveNoise s)) = 9/16 ∧
      K simple 1 t (δ 80 (curveNoise s)) (curveNoise s) (simple.x 1) =
        K simple 1 t (δ 80 (curveNoise s)) (curveNoise s) (simple.x 0) := by
  obtain ⟨hl, he⟩ := curveNoise_scale hs
  refine ⟨s, ⟨hs, hl, he, sub_eq_zero.mp hg⟩, ?_⟩
  rintro t ⟨ht, ht', hrat, _⟩
  have hd : 0 < δ 80 (curveNoise s) := by unfold δ; positivity
  exact (unique_scale simple (κ := 1) (τ := 9/16)
    (by norm_num) hd (by norm_num) (by norm_num)).unique ⟨ht, ht', hrat⟩ ⟨hs, hl, he⟩

/-- Two distinct positive noise levels give ties of the two lowest costs.
Uniqueness is asserted for the admissible scale, separately at each noise. -/
theorem simple_two_zeros :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ < 2/3 ∧ 2/3 < ρ₂ ∧ ρ₂ < 285/7 ∧
      ∀ ρ : ℝ, ρ = ρ₁ ∨ ρ = ρ₂ →
        ∃! s : ℝ, 0 < s ∧ δ 80 ρ < σ simple 1 s ∧ ratio simple 1 s (δ 80 ρ) = 9/16 ∧
          K simple 1 s (δ 80 ρ) ρ (simple.x 1) = K simple 1 s (δ 80 ρ) ρ (simple.x 0) := by
  obtain ⟨l, hl, hm, hn⟩ := curveNoise_zero_scale
  have hp : (0:ℝ) < 2/3 := by norm_num
  have hc : 0 ≤ curveNoise (2/3) := by rw [curveNoise_mid]; exact hp.le
  obtain ⟨s, ⟨hls, hsm⟩, hs⟩ := intermediate_value_Ioo hm.le (continuous_bottomGap hl hn.ge)
    ⟨bottomGap_zero_noise hl hm hn, bottomGap_mid⟩
  obtain ⟨t, ⟨hmt, htr⟩, ht⟩ := intermediate_value_Ioo' (by norm_num : (2:ℝ)/3 ≤ 2)
    (continuous_bottomGap hp hc) ⟨bottomGap_right, bottomGap_mid⟩
  have h₁ := hn.symm.trans_lt (curveNoise_strict hl hn.ge hls)
  have h₂ := (curveNoise_strict (hl.trans hls) h₁.le hsm).trans_eq curveNoise_mid
  have h₃ := curveNoise_mid.symm.trans_lt (curveNoise_strict hp hc hmt)
  have h₄ := (curveNoise_strict (hp.trans hmt) (hp.trans h₃).le htr).trans_eq curveNoise_right
  refine ⟨curveNoise s, curveNoise t, h₁, h₂, h₃, h₄, ?_⟩
  rintro ρ (rfl | rfl)
  · exact tie_at (hl.trans hls) h₁ hs
  · exact tie_at (hp.trans hmt) (hp.trans h₃) ht

end ICLShort.BoundaryExamples
