import Alignment.ShortScale
import Mathlib.Data.Finset.Max

/-! A noise-uniform obstruction to reversing the entire spectrum. -/
noncomputable section
namespace ICLShort

theorem ceiling_scalar {e b m Y w σ d ρ α τ : ℝ} (he : 0 < e) (hev : e < 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (hm : 0 ≤ m) (hm1 : m < 1)
    (hY : 2*m ≤ Y) (hY' : Y < 2) (hw : 0 ≤ w) (hwy : m*(1-Y) ≤ w)
    (hd : 0 < d) (hdσ : d < σ) (hdm : σ*m ≤ 1) (hed : σ*e = d)
    (hr : 0 ≤ ρ) (hrd : 1+ρ = α*d) (hτ : τ = 1-(1-e)*(1-m))
    (hcut : (1-2*τ)*(α-1) ≤ 1) :
    ((1-e)*b*(1-Y)-e) * ((ρ+d*(2*m-1))/(d*(1-m)+(σ-d)*b*w)) < 1 := by
  let B := (1-e)*b*(1-Y)-e
  let N := ρ+d*(2*m-1)
  let D := d*(1-m)+(σ-d)*b*w
  have hv := sub_pos.mpr hev
  have hσ := hd.trans hdσ
  have hterm := mul_nonneg (mul_pos (sub_pos.mpr hdσ) hb).le hw
  have hD : 0 < D := add_pos_of_pos_of_nonneg (mul_pos hd (sub_pos.mpr hm1)) hterm
  have hB : -1 < B := by
    dsimp [B]
    linarith only [mul_lt_mul_of_pos_left (show -1 < 1-Y by linarith only [hY'])
      (mul_pos hv hb), mul_le_of_le_one_right hv.le hb1]
  have hN : -D ≤ N := by
    dsimp [D,N]
    linarith only [mul_nonneg hd.le hm, hr, hterm]
  change B * (N / D) < 1
  rw [← mul_div_assoc]
  apply (div_lt_one hD).mpr
  rcases le_or_gt B 0 with hn | hp
  · have hh := mul_le_mul_of_nonpos_left hN hn
    linarith only [hh, mul_lt_mul_of_pos_right hB hD]
  have hy : 0 < 1-Y := by
    by_contra! h
    dsimp [B] at hp
    linarith only [hp, he, mul_nonpos_of_nonneg_of_nonpos (mul_pos hv hb).le h]
  have hc : B ≤ 1-2*τ := by
    dsimp [B]
    linarith only [hτ, mul_le_mul_of_nonneg_left hY hv.le,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv.le hb1) hy.le]
  have hf : 2*e < 1 := by
    linarith only [hτ, mul_nonneg hv.le hm, hc, hp]
  have hlt : 2*(d*m) < 1 := by
    rw [← hed]
    linarith only [mul_le_mul_of_nonneg_left hdm he.le, hf]
  have hlow : d ≤ D := by
    have hab : d < (σ-d)*b*(1-Y) := by
      have hh := mul_pos hσ hp
      dsimp [B] at hh
      rw [← hed]
      linarith only [hh]
    have ht := mul_le_mul_of_nonneg_left hwy (mul_pos (sub_pos.mpr hdσ) hb).le
    dsimp [D]
    linarith only [ht, mul_le_mul_of_nonneg_right hab.le hm]
  have hn : N < (α-1)*d := by dsimp [N]; linarith only [hlt, hrd]
  have hbd : B*(α-1) ≤ 1 := by
    rcases le_or_gt (α-1) 0 with hl | hl
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp.le hl) zero_le_one
    · exact le_trans (mul_le_mul_of_nonneg_right hc hl.le) hcut
  linarith only [mul_lt_mul_of_pos_left hn hp, mul_le_mul_of_nonneg_right hbd hd.le, hlow]

variable {n : ℕ} (μ : Law n) {κ s x z ρ α τ : ℝ}

theorem y_le_of_le (hs : 0 < s) (hz : 0 ≤ z) (hzx : z ≤ x) : y s z ≤ y s x := by
  rcases hzx.eq_or_lt with rfl | hzx
  · exact le_rfl
  · exact (y_lt hs hz hzx).le

/-- Two largest spectral points bracket a weighted mean in transformed coordinates. -/
theorem top_mean (hs : 0 < s) {i j : Fin n} (hi : μ.p i ≤ 1/2)
    (hlt : μ.x j < μ.x i) (hrest : ∀ k, k ≠ i → μ.x k ≤ μ.x j) :
    2 * h μ s ≤ y s (μ.x i) + y s (μ.x j) := by
  have hm : h μ s ≤ ∑ k, (μ.p k * y s (μ.x j) +
      if k = i then μ.p i * (y s (μ.x i) - y s (μ.x j)) else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hki : k = i
    · subst k
      simp only [ite_true]
      exact le_of_eq (by ring)
    · simp only [hki, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (y_le_of_le hs (μ.hx k) (hrest k hki)) (μ.hp k)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, μ.mass] at hm
  simp only [one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hm
  have hdiff := sub_pos.mpr (y_lt hs (μ.hx j) hlt)
  linarith only [hm, mul_le_mul_of_nonneg_right hi hdiff.le]

theorem top_theta (hs : 0 < s) (hz : 0 ≤ z) (htop : ∀ k, μ.x k ≤ x) :
    h μ s * (1-(y s x + y s z)) ≤ θ μ s := by
  have hm : h₂ μ s ≤ h μ s * (y s x + y s z) := by
    unfold h₂ h
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hl := (y_le_of_le hs (μ.hx i) (htop i)).trans
      (le_add_of_nonneg_right (y_bounds hs hz).1)
    have hm := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (μ.hp i) (y_bounds hs (μ.hx i)).1)
    linarith only [hm]
  unfold θ
  linarith only [hm]

/-- The two largest distinct eigenvalues stay strictly ordered at every finite
noise level on the closed side of the boundary. -/
theorem top_order (hκ : 0 < κ) (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hs : 0 < s) (ha : δ α ρ < σ μ κ s) (ht : ratio μ κ s (δ α ρ) = τ)
    (hcut : (1-2*τ)*(α-1) ≤ 1) {i j : Fin n} (hi : μ.p i ≤ 1/2)
    (hlt : μ.x j < μ.x i) (hrest : ∀ k, k ≠ i → μ.x k ≤ μ.x j) :
    K μ κ s (δ α ρ) ρ (μ.x i) < K μ κ s (δ α ρ) ρ (μ.x j) := by
  have hd : 0 < δ α ρ := div_pos (by linarith only [hρ]) hα
  have hp := hd.trans ha
  have he : 0 < ε μ κ s (δ α ρ) := div_pos hd hp
  have he' : ε μ κ s (δ α ρ) < 1 := (div_lt_one hp).mpr ha
  obtain ⟨hb0, hb, hb'⟩ := b_bounds μ hκ hs (below_kappa μ hκ hs hp)
  obtain ⟨h0, hh, hu, hs'⟩ := moments μ hs
  have hm := h0.trans hh
  have hσ : σ μ κ s * h μ s ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hs.le (sub_le_self 1 (div_nonneg hm hκ.le))) hm).trans hs'
  have ht' : ∀ k, μ.x k ≤ μ.x i := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · exact le_rfl
    · exact (hrest k hk).trans hlt.le
  have hy : y s (μ.x i) + y s (μ.x j) < 2 := by
    linarith only [(y_bounds hs (μ.hx i)).2, (y_bounds hs (μ.hx j)).2]
  have hc := ceiling_scalar he he' (hb0.trans_le hb) hb' hm hu (top_mean μ hs hi hlt hrest)
    hy (sub_nonneg.mpr hh) (top_theta μ hs (μ.hx j) ht') hd ha hσ
    (by unfold ε; field_simp) hρ (by unfold δ; field_simp) ht.symm hcut
  change ((1-ε μ κ s (δ α ρ))*b μ κ s*(1-(y s (μ.x i)+y s (μ.x j))) -
      ε μ κ s (δ α ρ)) * R μ κ s (δ α ρ) ρ < 1 at hc
  have hh' := mul_lt_mul_of_pos_right hc (sub_pos.mpr (y_lt hs (μ.hx j) hlt))
  unfold K
  apply (div_lt_div_iff_of_pos_right (sub_pos.mpr he')).mpr
  linarith only [hh']

/-- No ordering of the input indices is required. -/
theorem largest_pair (hn : 2 ≤ n) (hinj : Function.Injective μ.x) :
    ∃ i j, μ.x j < μ.x i ∧ (∀ k, k ≠ i → μ.x k ≤ μ.x j) := by
  let a : Fin n := ⟨0, by omega⟩
  let b₀ : Fin n := ⟨1, by omega⟩
  obtain ⟨i, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) μ.x
    ⟨a, Finset.mem_univ _⟩
  have hn' : (Finset.univ.erase i).Nonempty := by
    rcases eq_or_ne a i with he | he
    · have hba : b₀ ≠ a := by
        intro h
        have := congrArg Fin.val h
        simp [a, b₀] at this
      exact ⟨b₀, Finset.mem_erase.mpr ⟨he ▸ hba, Finset.mem_univ _⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩⟩
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image _ μ.x hn'
  refine ⟨i, j, lt_of_le_of_ne (ht j (Finset.mem_univ _)) ?_, ?_⟩
  · exact fun he => (Finset.mem_erase.mp hj).1 (hinj he)
  · exact fun k hk => hj' k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)

end ICLShort
